import Langlands.MathlibBase

/-!
# Unitarization of continuous matrix representations of compact groups

A continuous homomorphism from a compact group into `Matrix m m ℂ` is conjugate to one with
unitary values: average `(τ g⁻¹)ᴴ * τ g⁻¹` over the Haar measure and take a square root of the
resulting positive definite matrix (Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed.,
Section 5.1, the remark after Proposition 5.4).
-/

noncomputable section

open MeasureTheory
open scoped Matrix ComplexOrder MatrixOrder

set_option autoImplicit false

namespace Langlands.CompactUnitary

section Average

variable {K : Type*} [MeasurableSpace K] {μ : Measure K} {m : Type*} [Fintype m]

/-- The entrywise integral of a matrix-valued function. -/
def matrixIntegral (μ : Measure K) (F : K → Matrix m m ℂ) : Matrix m m ℂ :=
  Matrix.of fun a b => ∫ g, F g a b ∂μ

omit [Fintype m] in
theorem matrixIntegral_apply (F : K → Matrix m m ℂ) (a b : m) :
    matrixIntegral μ F a b = ∫ g, F g a b ∂μ := rfl

/-- Constant matrices move through the entrywise integral. -/
theorem mul_matrixIntegral_mul (F : K → Matrix m m ℂ)
    (hF : ∀ a b, Integrable (fun g => F g a b) μ) (A C : Matrix m m ℂ) :
    A * matrixIntegral μ F * C = matrixIntegral μ fun g => A * F g * C := by
  ext a b
  simp only [matrixIntegral_apply, Matrix.mul_apply]
  rw [integral_finsetSum _ fun d _ =>
    (integrable_finsetSum _ fun c _ => (hF c d).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_mul_const, integral_finsetSum _ fun c _ => (hF c d).const_mul _]
  simp only [integral_const_mul]

/-- The Hermitian form of an entrywise integral is the integral of the Hermitian forms. -/
theorem dotProduct_matrixIntegral_mulVec (F : K → Matrix m m ℂ)
    (hF : ∀ a b, Integrable (fun g => F g a b) μ) (x y : m → ℂ) :
    x ⬝ᵥ (matrixIntegral μ F *ᵥ y) = ∫ g, x ⬝ᵥ (F g *ᵥ y) ∂μ := by
  simp only [dotProduct, Matrix.mulVec, matrixIntegral_apply]
  rw [integral_finsetSum _ fun a _ =>
    (integrable_finsetSum _ fun b _ => (hF a b).mul_const _).const_mul _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun b _ => (hF a b).mul_const _]
  simp only [integral_mul_const]

omit [Fintype m] in
/-- The entrywise integral of Hermitian matrices is Hermitian. -/
theorem isHermitian_matrixIntegral (F : K → Matrix m m ℂ) (hF : ∀ g, (F g).IsHermitian) :
    (matrixIntegral μ F).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply, matrixIntegral_apply, matrixIntegral_apply, RCLike.star_def,
    ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change star (F g b a) = F g a b
  rw [← Matrix.conjTranspose_apply, (hF g).eq]

end Average

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  {m : Type*} [Fintype m] [DecidableEq m]

/-- **Weyl's unitarian trick for matrices.** A continuous homomorphism from a compact group into
the complex `m × m` matrices is conjugate to a homomorphism with unitary values. -/
def CompactMatrixUnitarizationStatement (K : Type*) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] (m : Type*) [Fintype m] [DecidableEq m] : Prop :=
  ∀ τ : K →* Matrix m m ℂ, Continuous τ →
    ∃ B : Matrix m m ℂ, IsUnit B ∧ ∀ k, B * τ k * B⁻¹ ∈ Matrix.unitaryGroup m ℂ

theorem exists_isUnit_conj_mem_unitaryGroup (τ : K →* Matrix m m ℂ) (hτ : Continuous τ) :
    ∃ B : Matrix m m ℂ, IsUnit B ∧ ∀ k, B * τ k * B⁻¹ ∈ Matrix.unitaryGroup m ℂ := by
  classical
  let _ : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
  let F : K → Matrix m m ℂ := fun g => (τ g⁻¹)ᴴ * τ g⁻¹
  have hτi : Continuous fun g : K => τ g⁻¹ := hτ.comp continuous_inv
  have hFc : Continuous F := hτi.matrix_conjTranspose.mul hτi
  have hF : ∀ a b, Integrable (fun g => F g a b) μ := fun a b =>
    (hFc.matrix_elem a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let H : Matrix m m ℂ := matrixIntegral μ F
  -- invariance of the averaged form
  have hinv : ∀ k, (τ k)ᴴ * H * τ k = H := by
    intro k
    rw [mul_matrixIntegral_mul F hF]
    ext a b
    simp only [H, matrixIntegral_apply]
    rw [← integral_mul_left_eq_self (fun g => F g a b) k⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only [F, mul_inv_rev, inv_inv, map_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  -- positivity of the averaged form
  have hherm : H.IsHermitian := isHermitian_matrixIntegral F fun g => by
    simp only [F]
    exact Matrix.isHermitian_conjTranspose_mul_self _
  have hpos : H.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx => ?_
    let r : K → ℝ := fun g => ∑ i, ‖(τ g⁻¹ *ᵥ x) i‖ ^ 2
    have hy : ∀ y : m → ℂ, star y ⬝ᵥ y = ((∑ i, ‖y i‖ ^ 2 : ℝ) : ℂ) := by
      intro y
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
      push_cast
      rfl
    have hr : ∀ g, star x ⬝ᵥ (F g *ᵥ x) = (r g : ℂ) := by
      intro g
      rw [← hy]
      change star x ⬝ᵥ (((τ g⁻¹)ᴴ * τ g⁻¹) *ᵥ x) = _
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [dotProduct_matrixIntegral_mulVec F hF, integral_congr_ae
      (Filter.Eventually.of_forall hr), integral_complex_ofReal]
    have hrc : Continuous r := continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (hτi.matrix_mulVec continuous_const)).norm.pow 2
    have hr1 : r 1 ≠ 0 := by
      simp only [r, inv_one, map_one, Matrix.one_mulVec]
      intro h0
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity] at h0
      exact hx (funext fun i => by simpa using h0 i (Finset.mem_univ i))
    have : 0 < ∫ g, r g ∂μ :=
      hrc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
        (fun g => by positivity) hr1
    exact_mod_cast this
  -- square root of the averaged form
  obtain ⟨B, hB, hHB⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hpos.isStrictlyPositive
  have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  refine ⟨B, hB, fun k => ?_⟩
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  calc (B * τ k * B⁻¹)ᴴ * (B * τ k * B⁻¹) = (B⁻¹)ᴴ * ((τ k)ᴴ * (Bᴴ * B) * τ k) * B⁻¹ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (B * B⁻¹)ᴴ * (B * B⁻¹) := by
        rw [← Matrix.star_eq_conjTranspose B, ← hHB, hinv, hHB, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hBB, Matrix.conjTranspose_one, Matrix.one_mul]

theorem compactMatrixUnitarization : CompactMatrixUnitarizationStatement K m :=
  fun τ hτ => exists_isUnit_conj_mem_unitaryGroup τ hτ

end Langlands.CompactUnitary
