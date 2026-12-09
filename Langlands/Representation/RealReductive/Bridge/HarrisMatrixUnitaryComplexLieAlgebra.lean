import Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryHarishChandraModule
import Langlands.Shimura.Unitary.HarrisUnitaryLieModel
import Langlands.Shimura.Unitary.HarrisUnitaryLieRealForm

/-! # The complexified Lie algebra of `⁰G` for `U(n - 1, 1)` as `𝔤𝔩_n(ℂ)`

The complexification `ℂ ⊗_ℝ 𝔩 → A` of the inclusion of a real Lie subalgebra `𝔩` of a complex
algebra `A` is injective when `𝔩 ∩ i𝔩 = 0` and surjective when `𝔩 + i𝔩 = A`. For
`R₀ = (clozelNoncompactUnitary n).zeroReductive _` this makes `harrisZeroLieHom n` an isomorphism
of complex Lie algebras onto `𝔤𝔩_n(ℂ)`, carrying the complexified compact Lie algebra
`R₀.kAlgebra` onto the compact Lie algebra `harrisUnitaryCompactLie n Unit ()` of the matrices
commuting with the signature matrix `J`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

section ComplexifiedInclusion

variable {A : Type*} [Ring A] [Algebra ℂ A] [Algebra ℝ A] [IsScalarTower ℝ ℂ A]
  (𝔩 : LieSubalgebra ℝ A)

omit [Algebra ℂ A] [IsScalarTower ℝ ℂ A] in
/-- Every element of `ℂ ⊗_ℝ 𝔩` is `1 ⊗ X₁ + i ⊗ X₂`. -/
theorem exists_eq_one_tmul_add_I_tmul (Y : ℂ ⊗[ℝ] 𝔩) :
    ∃ X₁ X₂ : 𝔩, Y = (1 : ℂ) ⊗ₜ[ℝ] X₁ + Complex.I ⊗ₜ[ℝ] X₂ := by
  induction Y using TensorProduct.inductionOn with
  | tmul z X =>
    refine ⟨z.re • X, z.im • X, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    apply Complex.ext <;> simp
  | add Y Z hY hZ =>
    obtain ⟨a, b, rfl⟩ := hY
    obtain ⟨c, d, rfl⟩ := hZ
    refine ⟨a + c, b + d, ?_⟩
    rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
    abel

/-- The complexified inclusion maps `1 ⊗ X₁ + i ⊗ X₂` to `X₁ + i X₂`. -/
theorem complexifiedInclusionLinear_one_tmul_add_I_tmul (X₁ X₂ : 𝔩) :
    complexifiedInclusionLinear 𝔩 ((1 : ℂ) ⊗ₜ[ℝ] X₁ + Complex.I ⊗ₜ[ℝ] X₂) =
      (X₁ : A) + Complex.I • (X₂ : A) := by
  rw [map_add, complexifiedInclusionLinear_tmul, complexifiedInclusionLinear_tmul, one_smul]

/-- If `𝔩 ∩ i𝔩 = 0`, the complexified inclusion is injective. -/
theorem complexifiedInclusionLinear_injective
    (h : ∀ X : 𝔩, Complex.I • (X : A) ∈ 𝔩 → X = 0) :
    Function.Injective (complexifiedInclusionLinear 𝔩) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro Y hY
  obtain ⟨X₁, X₂, rfl⟩ := exists_eq_one_tmul_add_I_tmul 𝔩 Y
  rw [complexifiedInclusionLinear_one_tmul_add_I_tmul] at hY
  have h2 : Complex.I • (X₂ : A) ∈ 𝔩 := by
    rw [eq_neg_of_add_eq_zero_right hY]
    exact neg_mem X₁.2
  obtain rfl := h X₂ h2
  have h1 : X₁ = 0 := by
    apply Subtype.ext
    simpa using hY
  rw [h1, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]

/-- If `𝔩 + i𝔩 = A`, the complexified inclusion is surjective. -/
theorem complexifiedInclusionLinear_surjective
    (h : ∀ a : A, ∃ X₁ X₂ : 𝔩, (X₁ : A) + Complex.I • (X₂ : A) = a) :
    Function.Surjective (complexifiedInclusionLinear 𝔩) := fun a => by
  obtain ⟨X₁, X₂, rfl⟩ := h a
  exact ⟨_, complexifiedInclusionLinear_one_tmul_add_I_tmul 𝔩 X₁ X₂⟩

end ComplexifiedInclusion

variable (n : ℕ)

local notation "𝕄" => Unit → Matrix (Fin n) (Fin n) ℂ
local notation "R₀" => (clozelNoncompactUnitary n).zeroReductive
  (clozelNoncompactUnitary_isInnerType n)
local notation "σ" => harrisArchimedeanInvolution n Unit ()
local notation "J" => signatureMatrix n (n - 1)
local notation "𝔨" => harrisUnitaryCompactLie n Unit ()

/-- The real Lie algebra of `⁰G` consists of the `X` with `σ X = -X`. -/
theorem mem_zeroReductive_lieAlgebra_iff_sigma (X : 𝕄) : X ∈ (R₀).lieAlgebra ↔ σ X = -X := by
  rw [mem_zeroReductive_lieAlgebra_iff]
  change X + σ X = 0 ↔ _
  rw [add_comm, ← eq_neg_iff_add_eq_zero]

/-- The signature adjoint is conjugate-linear for the action of `i`. -/
theorem harrisArchimedeanInvolution_I_smul (X : 𝕄) : σ (Complex.I • X) = -(Complex.I • σ X) := by
  rw [harrisUnitaryAdjoint_smul, Complex.star_def, Complex.conj_I, neg_smul]

/-- `𝔩 ∩ i𝔩 = 0` for the real Lie algebra `𝔩` of `⁰G`. -/
theorem eq_zero_of_I_smul_mem_zeroReductive_lieAlgebra (X : (R₀).lieAlgebra)
    (hX : Complex.I • (X : 𝕄) ∈ (R₀).lieAlgebra) : X = 0 := by
  have h1 := (mem_zeroReductive_lieAlgebra_iff_sigma n _).mp X.2
  have h2 := (mem_zeroReductive_lieAlgebra_iff_sigma n _).mp hX
  rw [harrisArchimedeanInvolution_I_smul, h1, smul_neg, neg_neg] at h2
  have h3 : (2 : ℂ) • (Complex.I • (X : 𝕄)) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h2]
    exact neg_add_cancel _
  apply Subtype.ext
  rw [smul_smul] at h3
  simpa using h3

/-- `𝔩 + i𝔩` is the whole matrix algebra: `a = (a - σ a)/2 + i (-i (a + σ a)/2)`. -/
theorem exists_zeroReductive_lieAlgebra_add_I_smul (a : 𝕄) :
    ∃ X₁ X₂ : (R₀).lieAlgebra, (X₁ : 𝕄) + Complex.I • (X₂ : 𝕄) = a := by
  have hσσ : σ (σ a) = a := (σ).apply_apply a
  have h1 : (2⁻¹ : ℂ) • (a - σ a) ∈ (R₀).lieAlgebra := by
    rw [mem_zeroReductive_lieAlgebra_iff_sigma, harrisUnitaryAdjoint_smul, map_sub (σ).linear]
    change star (2⁻¹ : ℂ) • (σ a - σ (σ a)) = _
    rw [hσσ, ← smul_neg, neg_sub]
    congr 1
    simp
  have h2 : (-(Complex.I * 2⁻¹)) • (a + σ a) ∈ (R₀).lieAlgebra := by
    have hc : star (-(Complex.I * 2⁻¹)) = Complex.I * 2⁻¹ := by
      simp [Complex.conj_I]
    rw [mem_zeroReductive_lieAlgebra_iff_sigma, harrisUnitaryAdjoint_smul, (σ).apply_add, hσσ, hc]
    module
  refine ⟨⟨_, h1⟩, ⟨_, h2⟩, ?_⟩
  change (2⁻¹ : ℂ) • (a - σ a) + Complex.I • ((-(Complex.I * 2⁻¹)) • (a + σ a)) = a
  rw [smul_smul, show Complex.I * -(Complex.I * 2⁻¹) = 2⁻¹ by
    linear_combination (-2⁻¹ : ℂ) * Complex.I_sq]
  module

/-- `harrisZeroLieHom n` is bijective. -/
theorem harrisZeroLieHom_bijective : Function.Bijective (harrisZeroLieHom n) :=
  ⟨complexifiedInclusionLinear_injective _ (eq_zero_of_I_smul_mem_zeroReductive_lieAlgebra n),
    complexifiedInclusionLinear_surjective _ (exists_zeroReductive_lieAlgebra_add_I_smul n)⟩

/-- The complexified Lie algebra of `⁰G` is `𝔤𝔩_n(ℂ)`. -/
def harrisZeroLieEquiv : (R₀).complexLieAlgebra ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Unit :=
  LieEquiv.ofBijective (harrisZeroLieHom n) (harrisZeroLieHom_bijective n)

@[simp]
theorem harrisZeroLieEquiv_apply (Y : (R₀).complexLieAlgebra) :
    harrisZeroLieEquiv n Y = harrisZeroLieHom n Y :=
  rfl

/-- For `X` in the real Lie algebra of `⁰G`, `X† = -X` exactly when `X` commutes with `J`. -/
theorem mem_realKAlgebra_iff_mem_compactLie (X : (R₀).lieAlgebra) :
    X ∈ (R₀).realKAlgebra ↔ HarrisUnitaryLieAlgebra.mk (X : 𝕄) ∈ 𝔨 := by
  have hσ := congrFun ((mem_zeroReductive_lieAlgebra_iff_sigma n _).mp X.2) ()
  rw [harrisArchimedeanInvolution_apply_self, Pi.neg_apply] at hσ
  have hJ : J * J = 1 := signatureMatrix_sq n (n - 1)
  rw [RealReductiveGroup.mem_realKAlgebra, RealReductiveGroup.zeroReductive_dagger,
    clozelNoncompactUnitary_dagger, piConjTranspose_apply, mem_harrisUnitaryCompactLie_iff]
  change star (X : 𝕄) = -(X : 𝕄) ↔ (X : 𝕄) () * J = J * (X : 𝕄) ()
  set M := (X : 𝕄) ()
  have hstar : star (X : 𝕄) = -(X : 𝕄) ↔ star M = -M := by
    constructor
    · intro h
      exact congrFun h ()
    · intro h
      funext u
      exact h
  rw [hstar]
  constructor
  · intro h
    rw [h, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at hσ
    calc M * J = J * M * J * J := by rw [hσ]
      _ = J * M * (J * J) := by rw [Matrix.mul_assoc]
      _ = J * M := by rw [hJ, Matrix.mul_one]
  · intro h
    calc star M = J * J * star M * (J * J) := by rw [hJ, Matrix.one_mul, Matrix.mul_one]
      _ = J * (J * star M * J) * J := by simp only [Matrix.mul_assoc]
      _ = -(J * M * J) := by rw [hσ, Matrix.mul_neg, Matrix.neg_mul]
      _ = -M := by rw [← h, Matrix.mul_assoc, hJ, Matrix.mul_one]

/-- The compact Lie algebra is stable under the signature adjoint. -/
theorem sigma_mem_compactLie {X : HarrisUnitaryLieAlgebra n Unit} (hX : X ∈ 𝔨) :
    HarrisUnitaryLieAlgebra.mk (σ X.matrices) ∈ 𝔨 := by
  rw [mem_harrisUnitaryCompactLie_iff] at hX ⊢
  change σ X.matrices () * J = J * σ X.matrices ()
  have hJ : J * J = 1 := signatureMatrix_sq n (n - 1)
  have hJs : star J = J := signatureMatrix_star n (n - 1)
  have hs : star (X.matrices ()) * J = J * star (X.matrices ()) := by
    have h := congrArg star hX
    rwa [star_mul, star_mul, hJs, eq_comm] at h
  rw [harrisArchimedeanInvolution_apply_self]
  calc J * star (X.matrices ()) * J * J = J * star (X.matrices ()) := by
        rw [Matrix.mul_assoc, hJ, Matrix.mul_one]
    _ = star (X.matrices ()) * J := hs.symm
    _ = J * (J * star (X.matrices ()) * J) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ, Matrix.one_mul]

/-- `harrisZeroLieHom n` carries `R₀.kAlgebra` onto the compact Lie algebra. -/
theorem harrisZeroLieHom_mem_compactLie_iff (Y : (R₀).complexLieAlgebra) :
    harrisZeroLieHom n Y ∈ 𝔨 ↔ Y ∈ (R₀).kAlgebra := by
  constructor
  · intro hY
    obtain ⟨X₁, X₂, rfl⟩ := exists_eq_one_tmul_add_I_tmul _ Y
    have hZ : HarrisUnitaryLieAlgebra.mk ((X₁ : 𝕄) + Complex.I • (X₂ : 𝕄)) ∈ 𝔨 := by
      rw [← complexifiedInclusionLinear_one_tmul_add_I_tmul]
      exact hY
    have hσZ := sigma_mem_compactLie n hZ
    have h1 := (mem_zeroReductive_lieAlgebra_iff_sigma n _).mp X₁.2
    have h2 := (mem_zeroReductive_lieAlgebra_iff_sigma n _).mp X₂.2
    have hσ : σ ((X₁ : 𝕄) + Complex.I • (X₂ : 𝕄)) = -(X₁ : 𝕄) + Complex.I • (X₂ : 𝕄) := by
      rw [(σ).apply_add, harrisArchimedeanInvolution_I_smul, h1, h2, smul_neg, neg_neg]
    change HarrisUnitaryLieAlgebra.mk (σ ((X₁ : 𝕄) + Complex.I • (X₂ : 𝕄))) ∈ 𝔨 at hσZ
    rw [hσ] at hσZ
    have hk1 : HarrisUnitaryLieAlgebra.mk (X₁ : 𝕄) ∈ 𝔨 := by
      have h := (𝔨).smul_mem (2⁻¹ : ℂ) ((𝔨).sub_mem hZ hσZ)
      convert h using 1
      apply HarrisUnitaryLieAlgebra.ext
      change (X₁ : 𝕄) = (2⁻¹ : ℂ) • (((X₁ : 𝕄) + Complex.I • (X₂ : 𝕄)) -
        (-(X₁ : 𝕄) + Complex.I • (X₂ : 𝕄)))
      module
    have hk2 : HarrisUnitaryLieAlgebra.mk (X₂ : 𝕄) ∈ 𝔨 := by
      have h := (𝔨).smul_mem (-(Complex.I * 2⁻¹)) ((𝔨).add_mem hZ hσZ)
      convert h using 1
      apply HarrisUnitaryLieAlgebra.ext
      change (X₂ : 𝕄) = (-(Complex.I * 2⁻¹)) • (((X₁ : 𝕄) + Complex.I • (X₂ : 𝕄)) +
        (-(X₁ : 𝕄) + Complex.I • (X₂ : 𝕄)))
      rw [show ((X₁ : 𝕄) + Complex.I • (X₂ : 𝕄)) + (-(X₁ : 𝕄) + Complex.I • (X₂ : 𝕄)) =
        (2 * Complex.I) • (X₂ : 𝕄) by module, smul_smul]
      rw [show -(Complex.I * 2⁻¹) * (2 * Complex.I) = 1 by
        linear_combination (-1 : ℂ) * Complex.I_sq, one_smul]
    rw [← LieSubalgebra.mem_toSubmodule, RealReductiveGroup.kAlgebra_toSubmodule]
    exact Submodule.add_mem _
      (Submodule.tmul_mem_baseChange_of_mem _ ((mem_realKAlgebra_iff_mem_compactLie n X₁).mpr hk1))
      (Submodule.tmul_mem_baseChange_of_mem _ ((mem_realKAlgebra_iff_mem_compactLie n X₂).mpr hk2))
  · intro hY
    rw [← LieSubalgebra.mem_toSubmodule, RealReductiveGroup.kAlgebra_toSubmodule_eq_span] at hY
    induction hY using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨X, hX, rfl⟩ := hx
      rw [TensorProduct.mk_apply, harrisZeroLieHom_one_tmul]
      exact (mem_realKAlgebra_iff_mem_compactLie n X).mp hX
    | zero => rw [map_zero]; exact (𝔨).zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact (𝔨).add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact (𝔨).smul_mem c hx

end Langlands.RealReductive
