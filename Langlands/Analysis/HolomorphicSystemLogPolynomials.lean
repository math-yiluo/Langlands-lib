import Langlands.Analysis.HolomorphicSystemNormalForm
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-! # Exponential-polynomial amplitudes of bounded logarithmic systems -/

noncomputable section

open Set
open scoped BigOperators IsMulCommutative

set_option autoImplicit false

namespace Langlands.Analysis

open Langlands.Algebra

variable {ι : Type*} [Fintype ι]

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The product of powers of the commuting normalized nilpotent parts. -/
def monodromyNilpotentMonomial (N : ι → A) (hcomm : ∀ i j, Commute (N i) (N j))
    (k : ι → ℕ) : A :=
  Finset.univ.noncommProd (fun i => N i ^ k i)
    (fun i _ j _ _ => (hcomm i j).pow_pow _ _)

private theorem subalgebra_val_prod (B : Subalgebra ℂ A) [IsMulCommutative B] (f : ι → B) :
    B.val (∏ i, f i) =
      Finset.univ.noncommProd (fun i => B.val (f i))
        (fun i _ j _ _ => (Commute.all (f i) (f j)).map B.val) :=
  (congrArg B.val (Finset.noncommProd_eq_prod Finset.univ f).symm).trans
    (Finset.map_noncommProd Finset.univ f _ B.val)

theorem monodromyTuplePower_eq_sum [DecidableEq ι] (χ : ι → ℂ) (N : ι → A) (d : ι → ℕ)
    (hcomm : ∀ i j, Commute (N i) (N j)) (s : ι → ℂ) :
    monodromyTuplePower χ N d hcomm s =
      Complex.exp (∑ i, s i * Complex.log (χ i)) •
        ∑ k ∈ Fintype.piFinset (fun i => Finset.range (d i)),
          (∏ i, Ring.choose (s i) (k i)) • monodromyNilpotentMonomial N hcomm k := by
  let B := Algebra.adjoin ℂ (Set.range N)
  let : IsMulCommutative B := Algebra.isMulCommutative_adjoin ℂ
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact hcomm i j)
  let b (i : ι) : B := ⟨N i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have hblock (i : ι) :
      B.val (monodromyBlockPower (χ i) (b i) (d i) (s i)) =
        monodromyBlockPower (χ i) (N i) (d i) (s i) := by
    simp only [monodromyBlockPower, nilpotentBinomialPower_eq_sum, map_smul, map_sum, map_pow]
    rfl
  have hmonomial (k : ι → ℕ) : B.val (∏ i, b i ^ k i) =
      monodromyNilpotentMonomial N hcomm k := by
    rw [subalgebra_val_prod]
    rfl
  calc
    _ = B.val (∏ i, monodromyBlockPower (χ i) (b i) (d i) (s i)) := by
      rw [subalgebra_val_prod, monodromyTuplePower]
      exact Finset.noncommProd_congr rfl (fun i _ => (hblock i).symm) _
    _ = _ := by
      simp only [monodromyBlockPower, nilpotentBinomialPower_eq_sum]
      rw [Finset.prod_smul, ← Complex.exp_sum, Finset.prod_univ_sum, map_smul, map_sum]
      simp only [Finset.prod_smul, map_smul, hmonomial]

end Algebra

variable {E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- One exponential times a finite sum of logarithmic polynomials with
holomorphic coefficient functions of the exponentiated coordinates. -/
def HasLogarithmicExponentialPolynomialForm
    (r : ι → ℝ) (μ : ι → ℂ) (F : logarithmicDomain r → E) : Prop :=
  ∃ (d : ι → ℕ) (Q : (ι → ℕ) → (ι → ℂ) → E),
    (∀ k, DifferentiableOn ℂ (Q k) (logarithmicPolydisc r)) ∧
    ∀ w (hw : w ∈ logarithmicDomain r),
      F ⟨w, hw⟩ = Complex.exp (∑ i, μ i * w i) •
        ∑ k ∈ Fintype.piFinset (fun i => Finset.range (d i)),
          (∏ i, Ring.choose (logarithmicPeriodParameter w i) (k i)) • Q k (coordinateExp w)

omit [DecidableEq ι] in
private theorem coordinateMonomial_coordinateExp (m : ℕ) (w : ι → ℂ) :
    coordinateMonomial m (coordinateExp w) = Complex.exp (∑ i, (m : ℂ) * w i) := by
  simp only [coordinateMonomial, coordinateExp, Complex.exp_sum, Complex.exp_nat_mul]

theorem HasLogarithmicMonodromyNormalForm.exists_exponentialPolynomialForm
    {r : ι → ℝ} {χ : ι → ℂ} {F : logarithmicDomain r → E}
    (h : HasLogarithmicMonodromyNormalForm r χ F) :
    ∃ μ : ι → ℂ, HasLogarithmicExponentialPolynomialForm r μ F := by
  obtain ⟨n, m, d, N, hcomm, v, Q, _, hQ, h⟩ := h
  let μ (i : ι) := Complex.log (χ i) / (2 * Real.pi * Complex.I) - (m : ℂ)
  let p (k : ι → ℕ) := monodromyNilpotentMonomial N hcomm k v
  refine ⟨μ, d, fun k z => Q z (p k), fun k => ?_, fun w hw => ?_⟩
  · exact (ContinuousLinearMap.apply ℂ E (p k)).differentiable.comp_differentiableOn hQ
  have h' := (h w hw).symm
  rw [coordinateMonomial_coordinateExp, monodromyTuplePower_eq_sum] at h'
  simp only [smul_apply, sum_apply, map_smul, map_sum] at h'
  rw [← inv_smul_smul₀ (Complex.exp_ne_zero (∑ i, (m : ℂ) * w i)) (F ⟨w, hw⟩),
    h', smul_smul, ← Complex.exp_neg, ← Complex.exp_add]
  congr 2
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [μ, logarithmicPeriodParameter, div_eq_mul_inv]
    ring

end Langlands.Analysis
