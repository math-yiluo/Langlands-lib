import Langlands.Endoscopy.Weighted.GenericAffine
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! # Contact equations for polynomial families of first jets -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open MvPolynomial

/-- Values and velocities in a family with polynomial coordinates. -/
structure PolynomialJet (τ κ K : Type*) [Field K] where
  value : τ → MvPolynomial κ K
  velocity : τ → MvPolynomial κ K

namespace PolynomialJet

variable {τ κ k K Ω : Type*} [Field k] [Field K] [Algebra k K]
    [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (P : PolynomialJet τ κ K)

/-- A common degree bound on the coordinates of the jet. -/
def Bounded (d : ℕ) : Prop :=
  (∀ i, (P.value i).totalDegree ≤ d) ∧ (∀ i, (P.velocity i).totalDegree ≤ d)

/-- The coefficient of order one after substituting the jet. -/
def direction [Fintype τ] (f : MvPolynomial τ k) : MvPolynomial κ K :=
  ∑ i, aeval P.value (pderiv i f) * P.velocity i

theorem degree_substitution (x : τ → MvPolynomial κ K) {d : ℕ}
    (hx : ∀ i, (x i).totalDegree ≤ d) (f : MvPolynomial τ k) :
    (aeval x f).totalDegree ≤ f.totalDegree * d := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  apply le_trans _ (Nat.mul_le_mul_right d (le_totalDegree hm))
  rw [Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hx i))

theorem degree_partial (f : MvPolynomial τ k) (i : τ) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hm))
  exact Finsupp.degree_mono tsub_le_self

theorem degree_direction [Fintype τ] (f : MvPolynomial τ k) {d : ℕ} (h : P.Bounded d) :
    (P.direction f).totalDegree ≤ f.totalDegree * d + d := by
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (h.2 i))
  exact (degree_substitution _ h.1 _).trans (Nat.mul_le_mul_right d (degree_partial f i))

theorem eval_substitution (y : κ → Ω) (f : MvPolynomial τ k) :
    aeval y (aeval P.value f) = aeval (fun i => aeval y (P.value i)) f := by
  have he : ((aeval y).restrictScalars k).comp (aeval P.value) =
      aeval (fun i => aeval y (P.value i)) := by
    ext i
    simp
  exact DFunLike.congr_fun he f

theorem eval_direction [Fintype τ] (y : κ → Ω) (f : MvPolynomial τ k) :
    aeval y (P.direction f) =
      ∑ i, aeval (fun j => aeval y (P.value j)) (pderiv i f) * aeval y (P.velocity i) := by
  simp only [direction, map_sum, map_mul, P.eval_substitution]

variable {ι : Type*} [Fintype ι] [Algebra.IsAlgebraic k K]
  {Y : ι → Ω} (hY : IsTranscendenceBasis K Y) {y : κ → Ω}

include hY in
theorem avoids_fixed {f : MvPolynomial τ k} (hf : f ≠ 0)
    (ha : GenericAffine k ∅ Y (fun i => aeval y (P.value i))) :
    aeval y (aeval P.value f) ≠ 0 := by
  have hi := GenericAffine.fixed ((Algebra.IsAlgebraic.isTranscendenceBasis_iff k K).mpr hY) ha
  rw [P.eval_substitution]
  exact fun h => hf (hi.eq_zero_of_aeval_eq_zero f h)

include hY in
theorem simple_moving [Fintype τ] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {f : MvPolynomial τ k} (hf : Squarefree f) {t : Ω}
    (ha : GenericAffine k {t} Y (Sum.elim (fun i => aeval y (P.velocity i))
      (fun i => aeval y (P.value i))))
    (hz : aeval y (aeval P.value f) = 0) : aeval y (P.direction f) ≠ 0 := by
  have hi := GenericAffine.moving ((Algebra.IsAlgebraic.isTranscendenceBasis_iff k K).mpr hY) ha
  rw [P.eval_substitution] at hz
  rw [P.eval_direction]
  exact IndependentComplement.simple p hi hf hz

end PolynomialJet
end Langlands.Endoscopy.Weighted
