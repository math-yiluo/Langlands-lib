import Langlands.Stabilization.Spectral.CasimirParameter
import Langlands.Stabilization.Spectral.AdelicSpectralNorms
import Langlands.Algebra.HarishChandra.HarishChandraMap

/-! # A lower bound at fixed imaginary size -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Langlands.Algebra.HarishChandra Langlands.Analysis Langlands.RealReductive

namespace Langlands.Stabilization.Spectral.CartanCasimir

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} (B : CartanCasimir H) {n : ℕ} (b : Module.Basis (Fin n) ℂ H)

/-- The inverse quadratic form takes real nonnegative values on covectors
with real coordinates in the given Cartan basis. -/
def Nonnegative : Prop :=
  ∀ f : H →ₗ[ℂ] ℂ, (∀ i, (f (b i)).im = 0) →
    0 ≤ (B.quadratic f).re ∧ (B.quadratic f).im = 0

private def covector (x : Fin n → ℝ) : H →ₗ[ℂ] ℂ :=
  b.constr ℂ (fun i => (x i : ℂ))

omit [FiniteDimensional ℂ L] in
private theorem covector_apply (x : Fin n → ℝ) (i : Fin n) :
    covector b x (b i) = (x i : ℂ) :=
  b.constr_basis ℂ _ i

private theorem re_quadratic (hp : B.Nonnegative b) (f : H →ₗ[ℂ] ℂ) :
    (B.quadratic f).re =
      (B.quadratic (covector b (fun i => (f (b i)).re))).re -
      (B.quadratic (covector b (fun i => (f (b i)).im))).re := by
  let g := covector b (fun i => (f (b i)).re)
  let h := covector b (fun i => (f (b i)).im)
  have hg (i) : (g (b i)).im = 0 := by simp [g, covector_apply]
  have hh (i) : (h (b i)).im = 0 := by simp [h, covector_apply]
  have hsum := (hp (g + h) (fun i => by simp only [LinearMap.add_apply, Complex.add_im,
    hg, hh, add_zero])).2
  have h₁ := (hp g hg).2
  have h₂ := (hp h hh).2
  have he : f = g + Complex.I • h := by
    apply b.ext
    intro i
    simp only [g, h, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, covector_apply]
    rw [mul_comm, Complex.re_add_im]
  change (B.quadratic f).re = (B.quadratic g).re - (B.quadratic h).re
  rw [he]
  simp only [quadratic, bilinFormInverseCovectorQuadratic, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at hsum h₁ h₂ ⊢
  linarith

private theorem continuous_quadratic :
    Continuous fun x => (B.quadratic (covector b x)).re := by
  have hc (y : H) : Continuous fun x => covector b x y := by
    have he : (fun x => covector b x y) =
        fun x => ∑ i, b.repr y i * (x i : ℂ) := by
      funext x
      conv_lhs => rw [← b.sum_repr y]
      simp only [map_sum, map_smul, smul_eq_mul, covector_apply]
    rw [he]
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_apply i)))
  simp only [quadratic, bilinFormInverseCovectorQuadratic_eq_sum _ _ b]
  exact Complex.continuous_re.comp (continuous_finsetSum _ (fun i _ => (hc _).mul (hc _)))

private theorem bounded_imaginary (S : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (t : ℝ) :
    ∃ M : ℝ, ∀ x, parameterSize S x = t → (B.quadratic (covector b x)).re ≤ M := by
  have hc : Continuous fun y => (B.quadratic (covector b (S.symm y))).re :=
    (B.continuous_quadratic b).comp S.symm.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : Fin n → ℝ) |t|).image hc).bddAbove
  refine ⟨M, fun x hx => hM ⟨S x, ?_, by simp only [S.symm_apply_apply]⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro i
  have hi : (S x i) ^ 2 ≤ ∑ j, (S x j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (S x j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs, ← sq_le_sq, ← hx, parameterSize, Real.sq_sqrt
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact hi

/-- The metric on imaginary parts can differ from the quadratic form of
the Casimir. No restriction on real parts of parameters is needed. -/
theorem lower_bound (hC : IsSplitCartan H) (hp : B.Nonnegative b)
    (S : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (t : ℝ) :
    ∃ M : ℝ, ∀ (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ)
      (Λ : H →ₗ[ℂ] ℂ), IsHarishChandraParameter H Λ χ →
      parameterSize S (fun i => (Λ (b i)).im) = t → -M ≤ (χ B.element).re := by
  obtain ⟨C⟩ := hC.nonempty_weightBasis
  obtain ⟨X, hX⟩ := C.exists_isRealRegular
  obtain ⟨M, hM⟩ := B.bounded_imaginary b S t
  refine ⟨M + (B.quadratic (C.rho X)).re, ?_⟩
  intro χ Λ hΛ ht
  rw [B.value hC C hX hΛ, Complex.sub_re, B.re_quadratic b hp Λ]
  have hpos := (hp (covector b (fun i => (Λ (b i)).re)) (by simp [covector_apply])).1
  linarith [hM _ ht]

end Langlands.Stabilization.Spectral.CartanCasimir
