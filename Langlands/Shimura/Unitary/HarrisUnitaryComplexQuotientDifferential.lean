import Langlands.Shimura.Unitary.HarrisUnitaryRealQuotientDifferential
import Langlands.Representation.Archimedean.PrincipalSeriesGKModule

/-! # The complexified norm-one quotient differential -/

noncomputable section

open scoped Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura

open Langlands.QuotientIntegration

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "𝔤₀" => HarrisUnitaryLieModel n I d
local notation "𝔤" => HarrisUnitaryLieAlgebra n I
local notation "J" => Complex.I

omit [Fintype I] in
private theorem involution_I_smul (A : M) : σ (J • A) = -(J • σ A) := by
  funext i
  let S := signatureMatrix n (if i = d then n - 1 else n)
  change S * star (J • A i) * S = -(J • (S * star (A i) * S))
  rw [star_smul, show star J = -J from Complex.conj_I, Matrix.mul_smul, Matrix.smul_mul, neg_smul]

private def skewPart : M →ₗ[ℝ] 𝔤₀ :=
  ((1 / 2 : ℝ) • (LinearMap.id - (σ).linear)).codRestrict 𝔤₀ fun X => by
    change (1 / 2 : ℝ) • (X - σ X) ∈ 𝔤₀
    rw [mem_harrisUnitaryLieModel_iff, (σ).apply_smul, map_sub (σ).linear, (σ).apply_apply,
      ← smul_neg, neg_sub]

private theorem skewPart_coe (X : 𝔤₀) : skewPart (X : M) = X := by
  apply Subtype.ext
  have hX := (mem_harrisUnitaryLieModel_iff (X := (X : M))).1 X.property
  change (1 / 2 : ℝ) • ((X : M) - σ X) = X
  rw [hX, sub_neg_eq_add, ← two_smul ℝ (X : M), smul_smul]
  norm_num

private theorem skewPart_I_coe (X : 𝔤₀) : skewPart (d := d) (J • (X : M)) = 0 := by
  apply Subtype.ext
  have hX := (mem_harrisUnitaryLieModel_iff (X := (X : M))).1 X.property
  change (1 / 2 : ℝ) • (J • (X : M) - σ (J • (X : M))) = 0
  rw [involution_I_smul, hX, smul_neg, neg_neg, sub_self, smul_zero]

private theorem skewPart_decomposition (X : 𝔤) :
    HarrisUnitaryLieAlgebra.mk (skewPart (d := d) X.matrices : M) +
      (-J) • HarrisUnitaryLieAlgebra.mk (skewPart (d := d) (J • X.matrices) : M) = X := by
  apply HarrisUnitaryLieAlgebra.ext
  let A := X.matrices
  change (1 / 2 : ℝ) • (A - σ A) + (-J) • ((1 / 2 : ℝ) • (J • A - σ (J • A))) = A
  have hhalf (B : M) : (1 / 2 : ℝ) • B = (1 / 2 : ℂ) • B := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    congr 1
    norm_num
  rw [involution_I_smul, sub_neg_eq_add, ← smul_add, hhalf, hhalf, smul_smul, smul_smul]
  have hscalar : (-J) * (1 / 2 : ℂ) * J = 1 / 2 := by
    rw [mul_assoc, mul_left_comm, neg_mul, Complex.I_mul_I, neg_neg, mul_one]
  rw [hscalar]
  module

/-- Every direction in the complex norm-one Lie algebra is a complex linear
combination of real exponential directions. -/
theorem exists_harrisUnitaryRealDirections (X : 𝔤) :
    ∃ Y Z : 𝔤₀, X = HarrisUnitaryLieAlgebra.mk (Y : M) +
      (-J) • HarrisUnitaryLieAlgebra.mk (Z : M) :=
  ⟨skewPart X.matrices, skewPart (J • X.matrices), (skewPart_decomposition X).symm⟩

variable (Δ : Subgroup (HarrisUnitaryGroup n I d))

local notation "FΔ" => harrisUnitarySmoothQuotient n I d Δ
local notation "EΔ" => Module.End ℂ FΔ
local notation "Dᵣ" => harrisUnitaryRealRightAction Δ

private theorem lie_expand {L : Type*} [LieRing L] [LieAlgebra ℂ L] (a b a' b' : L) (c : ℂ) :
    ⁅a + c • b, a' + c • b'⁆ = ⁅a, a'⁆ + c • ⁅b, a'⁆ + c • (⁅a, b'⁆ + c • ⁅b, b'⁆) := by
  simp only [add_lie, lie_add, smul_lie, lie_smul, smul_add]

private def complexLinearRightAction : M →ₗ[ℂ] EΔ :=
  let a : M →ₗ[ℝ] EΔ := (Dᵣ).comp skewPart
  let L : M → EΔ := fun X => a X - J • a (J • X)
  have hAdd (X Y : M) : L (X + Y) = L X + L Y := by
    simp only [L, smul_add, map_add]
    abel
  have hReal (r : ℝ) (X : M) : L ((r : ℂ) • X) = (r : ℂ) • L X := by
    simp only [L, Complex.coe_smul, map_smul, smul_comm J r]
    rw [show (r : ℂ) • (a X - J • a (J • X)) = (r : ℂ) • a X - (r : ℂ) • J • a (J • X) from
      smul_sub (r : ℂ) (a X) (J • a (J • X))]
    congr 1
  have hI (X : M) : L (J • X) = J • L X := by
    have hJJ : J • J • X = -X := by rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    simp only [L]
    have e1 : J • (a X - J • a (J • X)) = J • a X - J • J • a (J • X) :=
      smul_sub J (a X) (J • a (J • X))
    have e2 : J • J • a (J • X) = (J * J) • a (J • X) := smul_smul J J (a (J • X))
    have e3 : (J * J) • a (J • X) = -a (J • X) := by
      rw [Complex.I_mul_I]
      exact neg_one_smul ℂ (a (J • X))
    rw [hJJ, map_neg, smul_neg, sub_neg_eq_add, e1, e2, e3]
    abel
  { toFun := L
    map_add' := hAdd
    map_smul' c X := by
      rw [← Complex.re_add_im c]
      simp only [add_smul, ← smul_smul, hAdd, hReal, hI, RingHom.id_apply] }

private theorem complexLinearRightAction_real (X : 𝔤₀) :
    complexLinearRightAction Δ (X : M) = Dᵣ X := by
  change Dᵣ (skewPart (X : M)) - J • Dᵣ (skewPart (J • (X : M))) = Dᵣ X
  rw [skewPart_coe, skewPart_I_coe, map_zero, smul_zero]
  exact sub_zero (Dᵣ X)

private def complexRightActionLinear : 𝔤 →ₗ[ℂ] EΔ where
  toFun X := complexLinearRightAction Δ X.matrices
  map_add' X Y := by rw [HarrisUnitaryLieAlgebra.matrices_add, map_add]
  map_smul' c X := by simp only [HarrisUnitaryLieAlgebra.matrices_smul, map_smul, RingHom.id_apply]

private theorem complexRightActionLinear_lie_real (X Y : 𝔤₀) :
    complexRightActionLinear Δ
      ⁅HarrisUnitaryLieAlgebra.mk (X : M), HarrisUnitaryLieAlgebra.mk (Y : M)⁆ =
      ⁅Dᵣ X, Dᵣ Y⁆ := by
  let C := (X : M) * (Y : M) - (Y : M) * (X : M)
  have hX := (mem_harrisUnitaryLieModel_iff (X := (X : M))).1 X.property
  have hY := (mem_harrisUnitaryLieModel_iff (X := (Y : M))).1 Y.property
  have hC : C ∈ 𝔤₀ := by
    rw [mem_harrisUnitaryLieModel_iff]
    change σ ((X : M) * (Y : M) - (Y : M) * (X : M)) = -C
    rw [map_sub (σ).linear, (σ).apply_mul, (σ).apply_mul, hX, hY, neg_mul_neg, neg_mul_neg, neg_sub]
  change complexLinearRightAction Δ C = _
  rw [complexLinearRightAction_real Δ (⟨C, hC⟩ : 𝔤₀)]
  exact (harrisUnitaryRealRightAction_lie Δ X Y ⟨C, hC⟩ rfl).symm

/-- The complex-linear infinitesimal action of the norm-one group on its smooth quotient. -/
def harrisUnitarySmoothDifferential : 𝔤 →ₗ⁅ℂ⁆ EΔ where
  toLinearMap := complexRightActionLinear Δ
  map_lie' := by
    intro X Y
    obtain ⟨X₁, X₂, rfl⟩ := exists_harrisUnitaryRealDirections (d := d) X
    obtain ⟨Y₁, Y₂, rfl⟩ := exists_harrisUnitaryRealDirections (d := d) Y
    change complexRightActionLinear Δ ⁅_, _⁆ =
      ⁅complexRightActionLinear Δ _, complexRightActionLinear Δ _⁆
    have hReal (T : 𝔤₀) :
        complexRightActionLinear Δ (HarrisUnitaryLieAlgebra.mk (T : M)) = Dᵣ T :=
      complexLinearRightAction_real Δ T
    simp only [add_lie, lie_add, smul_lie, lie_smul, map_add, map_smul,
      complexRightActionLinear_lie_real, hReal]
    exact (lie_expand _ _ _ _ (-J)).symm

/-- The complexified differential restricts to the derivative along a real tangent. -/
theorem harrisUnitarySmoothDifferential_real (Y : 𝔤₀) :
    harrisUnitarySmoothDifferential Δ (HarrisUnitaryLieAlgebra.mk (Y : M)) = Dᵣ Y :=
  complexLinearRightAction_real Δ Y

/-- The norm-one quotient action differentiates all curves of the published tangent model. -/
theorem isHarrisUnitarySmoothQuotientDifferential :
    IsHarrisUnitarySmoothQuotientDifferential n I d Δ (harrisUnitarySmoothDifferential Δ) := by
  intro γ X hγ f x
  have hD := hγ.hasDerivAt_matrix
  let Y : 𝔤₀ := ⟨X.matrices, mem_harrisUnitaryLieModel_of_hasDerivAt hγ.1 hD⟩
  have hY : HarrisUnitaryLieAlgebra.mk (Y : M) = X := HarrisUnitaryLieAlgebra.mk_matrices X
  rw [← hY, harrisUnitarySmoothDifferential_real]
  exact harrisUnitaryRealRightAction_hasDerivAt Δ Y f x hγ.1 hD

end Langlands.Shimura
