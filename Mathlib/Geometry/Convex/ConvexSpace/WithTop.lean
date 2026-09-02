/-
Copyright (c) 2026 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Data.Finsupp.Option
public import Mathlib.Geometry.Convex.ConvexSpace.Order

import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# Adjoining a top or bottom element to a convex space

Adjoining a top/bottom element to a convex space `X` again gives a convex space, by setting
any convex combination that puts positive weight on `⊤`/`⊥` to `⊤`/`⊥`.

Although this construction is also valid for `Option`, we refrain from adding it as we have no
application in mind. The `WithTop` and `WithBot` versions are useful to talk about convex functions
taking extended values.
-/

public noncomputable section

namespace Convexity
variable {R X : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]

namespace StdSimplex

/-- Turn a distribution on `WithTop X` putting no weight on `⊤` into a distribution on `X`.

If `R` were a field, one could relax `w.weights ⊤ = 0` to `w.weights ⊤ ≠ 1`. We do not provide this
version of the operation at this time. -/
@[expose, to_dual (dont_translate := R) (attr := simps)
/-- Turn a distribution on `WithBot X` putting no weight on `⊥` into a distribution on `X`.

If `R` were a field, one could relax `w.weights ⊥ = 0` to `w.weights ⊥ ≠ 1`. We do not provide this
version of the operation at this time. -/]
def untop (w : StdSimplex R (WithTop X)) (hw : w.weights ⊤ = 0) : StdSimplex R X where
  weights := w.weights.withTopSome
  nonneg x := w.weights_nonneg (x : WithTop X)
  total := by rw [← w.total, ← Finsupp.sum_withTopSome_add rfl, hw, add_zero]

@[to_dual (attr := simp)]
lemma map_untop_some (w : StdSimplex R (WithTop X)) (hw) :
    (w.untop hw).map WithTop.some = w := by
  ext b
  induction b with
  | top => rw [weights_map, Finsupp.mapDomain_of_notMem_range _ _ (by simp), hw]
  | coe x =>
    rw [weights_map, Finsupp.mapDomain_apply_of_injective WithTop.coe_injective, weights_untop,
      Finsupp.withTopSome_apply]

@[to_dual (attr := simp)]
lemma untop_map_some (w : StdSimplex R X) (hw) : (w.map WithTop.some).untop hw = w := by
  ext x; simp [Finsupp.mapDomain_apply_of_injective WithTop.coe_injective]

@[to_dual]
lemma mem_range_map_withTopSome {w : StdSimplex R (WithTop X)} :
    w ∈ Set.range (map WithTop.some) ↔ w.weights ⊤ = 0 where
  mp := by rintro ⟨v, rfl⟩; rw [weights_map, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
  mpr hw := ⟨w.untop hw, map_untop_some w hw⟩

end StdSimplex

open StdSimplex

section ConvexSpace
variable [ConvexSpace R X] {w : StdSimplex R (WithTop X)}

/-- Auxiliary definition for the convex space structure on `WithTop X`: a convex combination
putting positive weight on `⊤` is `⊤`, and any other is the convex combination in `X`. -/
@[to_dual (dont_translate := R)
/-- Auxiliary definition for the convex space structure on `WithBot X`: a convex combination
putting positive weight on `⊥` is `⊥`, and any other is the convex combination in `X`. -/]
private def sConvexCombWithTop (w : StdSimplex R (WithTop X)) : WithTop X :=
  open scoped Classical in if hw : w.weights ⊤ = 0 then (w.untop hw).sConvexComb else ⊤

@[to_dual]
private lemma sConvexCombWithTop_map_some (w : StdSimplex R X) :
    sConvexCombWithTop (w.map WithTop.some) = w.sConvexComb := by
  simp [sConvexCombWithTop, Finsupp.mapDomain_apply]

@[to_dual]
private lemma sConvexCombWithTop_eq_top (w : StdSimplex R (WithTop X)) :
    sConvexCombWithTop w = ⊤ ↔ w.weights ⊤ ≠ 0 := by simp [sConvexCombWithTop]

/-- Adjoining a top element to a convex space gives a convex space in which `⊤` is absorbing:
a convex combination putting positive weight on `⊤` is equal to `⊤`. -/
@[no_expose, to_dual (dont_translate := R)
/-- Adjoining a bottom element to a convex space gives a convex space in which `⊥` is absorbing:
a convex combination putting positive weight on `⊥` is equal to `⊥`. -/]
instance : ConvexSpace R (WithTop X) := .mk
  (sConvexComb := sConvexCombWithTop)
  (single := fun x ↦ by
    induction x with
    | top => simp [sConvexCombWithTop_eq_top]
    | coe a => rw [← map_single, sConvexCombWithTop_map_some, sConvexComb_single])
  (assoc := fun F ↦ by
    classical
    by_cases hF : ∀ v ∈ F.weights.support, v.weights (⊤ : WithTop X) = 0
    · obtain ⟨G, rfl⟩ : F ∈ Set.range (map (map WithTop.some)) := by
        grind [mem_range_map_iff, mem_range_map_withTopSome]
      simp only [map_map, sConvexCombWithTop_map_some]
      rw [← map_map, sConvexCombWithTop_map_some, ← map_sConvexComb, sConvexCombWithTop_map_some,
        sConvexComb_sConvexComb]
    · obtain ⟨v₀, hv₀, hv₀'⟩ : ∃ v, F.weights v ≠ 0 ∧ v.weights ⊤ ≠ 0 := by simpa using hF
      have : v₀ ∈ F.weights.support := by simpa using hv₀
      have h₂ : sConvexCombWithTop F.sConvexComb = ⊤ := by
        simp only [sConvexCombWithTop_eq_top, weights_sConvexComb, Finsupp.sum, ne_eq,
          FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        positivity
      simpa [h₂, sConvexCombWithTop_eq_top, ← Finsupp.mem_support_iff] using hF)

@[to_dual]
lemma sConvexComb_withTop_eq_some (hw : w.weights ⊤ = 0) :
    sConvexComb w = ↑(w.untop hw).sConvexComb := dite_eq_left hw

@[to_dual (attr := simp)]
lemma sConvexComb_withTop_eq_top : sConvexComb w = ⊤ ↔ w.weights ⊤ ≠ 0 :=
  sConvexCombWithTop_eq_top w

@[to_dual (attr := simp)]
lemma sConvexComb_map_withTopSome (v : StdSimplex R X) :
    sConvexComb (v.map WithTop.some) = ↑v.sConvexComb :=
  sConvexCombWithTop_map_some v

@[to_dual (attr := fun_prop)]
lemma isAffineMap_withTopSome : IsAffineMap R (.some : X → WithTop X) :=
  ⟨fun v ↦ (sConvexComb_map_withTopSome v).symm⟩

end ConvexSpace

/-! ### Ordered convex space structure -/

section IsOrderedConvexSpace
variable [LinearOrder X]

namespace StdSimplex

@[simp] lemma upperMass_untop (w : StdSimplex R (WithTop X)) (hw : w.weights ⊤ = 0) (x : X) :
    (w.untop hw).upperMass x = w.upperMass (x : WithTop X) := by
  conv_rhs => rw [← map_untop_some w hw]
  rw [upperMass_map, upperMass_eq_finsuppSum]
  simp only [WithTop.coe_le_coe]

@[simp] lemma upperMass_unbot (w : StdSimplex R (WithBot X)) (hw : w.weights ⊥ = 0) (x : X) :
    (w.unbot hw).upperMass x = w.upperMass (x : WithBot X) := by
  conv_rhs => rw [← map_unbot_some w hw]
  rw [upperMass_map, upperMass_eq_finsuppSum]
  simp only [WithBot.coe_le_coe]

end StdSimplex

variable [ConvexSpace R X] [IsOrderedConvexSpace R X]

/-- Adjoining a top element to an ordered convex space gives an ordered convex space. -/
instance : IsOrderedConvexSpace R (WithTop X) where
  monotone_sConvexComb w₁ w₂ h := by
    by_cases h₂ : w₂.weights ⊤ = 0
    · -- `w₂` puts no weight on `⊤`, hence neither does the smaller `w₁`.
      have h₁ : w₁.weights ⊤ = 0 := by
        have hle := StdSimplex.upperMass_le_upperMass h (⊤ : WithTop X)
        rw [StdSimplex.upperMass_top, StdSimplex.upperMass_top, h₂] at hle
        exact le_antisymm hle (w₁.weights_nonneg ⊤)
      rw [sConvexComb_withTop_eq_some h₁, sConvexComb_withTop_eq_some h₂, WithTop.coe_le_coe]
      exact monotone_sConvexComb <| StdSimplex.le_def.2 fun x ↦ by
        simpa using StdSimplex.upperMass_le_upperMass h (x : WithTop X)
    · rw [sConvexComb_withTop_eq_top.2 h₂]
      exact le_top

/-- Adjoining a bottom element to an ordered convex space gives an ordered convex space. -/
instance : IsOrderedConvexSpace R (WithBot X) where
  monotone_sConvexComb w₁ w₂ h := by
    by_cases h₁ : w₁.weights ⊥ = 0
    · -- `w₁` puts no weight on `⊥`; since its support lies above its minimum, which is not `⊥`,
      -- neither does the larger `w₂`.
      have h₂ : w₂.weights ⊥ = 0 := by
        by_contra hbot
        have hmin := StdSimplex.forall_le_of_le h
          (x := w₁.weights.support.min' w₁.support_weights_nonempty)
          fun y hy ↦ Finset.min'_le _ _ (Finsupp.mem_support_iff.2 hy)
        have hmem := Finset.min'_mem _ w₁.support_weights_nonempty
        rw [le_bot_iff.1 (hmin hbot)] at hmem
        exact Finsupp.mem_support_iff.1 hmem h₁
      rw [sConvexComb_withBot_eq_some h₁, sConvexComb_withBot_eq_some h₂, WithBot.coe_le_coe]
      exact monotone_sConvexComb <| StdSimplex.le_def.2 fun x ↦ by
        simpa using StdSimplex.upperMass_le_upperMass h (x : WithBot X)
    · rw [sConvexComb_withBot_eq_bot.2 h₁]
      exact bot_le

end IsOrderedConvexSpace
end Convexity
