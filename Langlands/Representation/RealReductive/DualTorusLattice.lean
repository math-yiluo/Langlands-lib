import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Mul

/-! # Evaluation of cocharacters on the dual torus

A point of the dual torus fixed by the coordinate action of `Sᵀ` evaluates
each lattice difference `k - S k` to one. A nontrivial evaluation therefore
certifies the corresponding lattice obstruction.
-/

namespace Langlands.RealReductive

open scoped BigOperators Matrix

variable {ι C : Type*} [Fintype ι] [CommGroup C]

/-- In cocharacter coordinates a dual torus point evaluates a lattice vector
as the product of the dual coordinates raised to its integral entries. -/
def dualTorusEvaluation (t : ι → C) : Multiplicative (ι → ℤ) →* C where
  toFun a := ∏ j, t j ^ a.toAdd j
  map_one' := by
    change (∏ j, t j ^ (0 : ℤ)) = 1
    simp
  map_mul' a b := by
    change (∏ j, t j ^ (a.toAdd j + b.toAdd j)) =
      (∏ j, t j ^ a.toAdd j) * (∏ j, t j ^ b.toAdd j)
    simp only [zpow_add, Finset.prod_mul_distrib]

/-- The transpose action on dual coordinates is characterized by evaluation
on the image of the lattice action. -/
theorem dualTorusEvaluation_mulVec (S : Matrix ι ι ℤ) (t : ι → C) (a : ι → ℤ) :
    dualTorusEvaluation t (Multiplicative.ofAdd (S *ᵥ a)) =
      dualTorusEvaluation (fun j => ∏ i, t i ^ S i j) (Multiplicative.ofAdd a) := by
  have expand (x : C) (f : ι → ℤ) : x ^ (∑ j, f j) = ∏ j, x ^ f j := by
    change zpowersHom C x (Multiplicative.ofAdd (∑ j, f j)) =
      ∏ j, zpowersHom C x (Multiplicative.ofAdd (f j))
    rw [ofAdd_sum, map_prod]
  change (∏ i, t i ^ (S *ᵥ a) i) = ∏ j, ((∏ i, t i ^ S i j) ^ a j)
  simp only [Matrix.mulVec_apply_eq_sum, expand, ← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]

/-- A fixed point of the dual torus with nontrivial evaluation on `a` shows
that `a` is outside the image of `1 - S` on the lattice. -/
theorem not_eq_sub_mulVec_of_fixed_dual_point (S : Matrix ι ι ℤ) (t : ι → C)
    (ht : ∀ j, (∏ i, t i ^ S i j) = t j) (a : ι → ℤ)
    (ha : dualTorusEvaluation t (Multiplicative.ofAdd a) ≠ 1) :
    ∀ k, a ≠ k - S *ᵥ k := by
  intro k hk
  have hfixed : dualTorusEvaluation t (Multiplicative.ofAdd (S *ᵥ k)) =
      dualTorusEvaluation t (Multiplicative.ofAdd k) := by
    rw [dualTorusEvaluation_mulVec, funext ht]
  apply ha
  rw [hk]
  change dualTorusEvaluation t (Multiplicative.ofAdd k / Multiplicative.ofAdd (S *ᵥ k)) = 1
  simp only [map_div, hfixed, div_self']

end Langlands.RealReductive
