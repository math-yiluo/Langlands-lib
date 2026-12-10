import Langlands.Geometry.Manifold.LinearLieGroup.DiagonalConjugationCoordinates
import Langlands.Shimura.PEL.HarrisNormOneTemperedComplexification

/-! # Diagonal conjugation coordinates on the Harris norm-one group -/

noncomputable section

open NumberField Algebra NormedSpace
open Langlands.LinearLieGroup Langlands.Geometry.Manifold
open scoped Classical Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G₁" => ↥(normOne σ)
local notation "I" => E →+* ℝ
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "𝔧" => normOneMatrixLie D C
local notation "J" => (normOneMatrixUnit D C).range
local notation "τ" => harrisArchimedeanInvolution n I C.distinguished
local notation "ρ" => normOneMatrixRealization D C
local notation "e" => normOneMatrixEquiv D C
local notation "h𝔧" => normOneMatrixExp D C

private local instance : TopologicalSpace M :=
  (inferInstance : PseudoMetricSpace M).toUniformSpace.toTopologicalSpace

private def skewProjection : M →L[ℝ] 𝔧 :=
  (normOneMatrixRealForm D C).re.toContinuousLinearMap

private theorem skewProjection_val (X : M) :
    (skewProjection D C X : M) = (2 : ℝ)⁻¹ • (X - τ X) :=
  rfl

private theorem skewProjection_inclusion (X : 𝔧) : skewProjection D C X = X :=
  (normOneMatrixRealForm D C).re_incl X

private theorem involution_conjugation (g : G₁) (X : M) :
    τ (ρ g * X * ρ g⁻¹) = ρ g * τ X * ρ g⁻¹ := by
  let c : ℝ := multiplier σ g.val
  have hg : ρ g * τ (ρ g) = algebraMap ℝ M c := pointMatrices_similitude D C g.val
  have h : τ (ρ g) = c • ρ g⁻¹ := by
    calc
      _ = (ρ g⁻¹ * ρ g) * τ (ρ g) := by
        rw [← map_mul, inv_mul_cancel, map_one, one_mul]
      _ = _ := by
        rw [mul_assoc, hg, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  have hi : ρ g = c • τ (ρ g⁻¹) := by
    simpa only [(τ).apply_apply, (τ).apply_smul] using congrArg (fun Y : M => τ Y) h
  calc
    _ = τ (ρ g⁻¹) * τ X * (c • ρ g⁻¹) := by
      rw [(τ).apply_mul, (τ).apply_mul, h, mul_assoc]
    _ = (c • τ (ρ g⁻¹)) * τ X * ρ g⁻¹ := by
      rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
    _ = _ := by rw [← hi]

private theorem matrixEquiv_inv_val (x : G₁) :
    (((e x).val⁻¹ : Mˣ) : M) = ρ x⁻¹ := by
  change (((e x)⁻¹ : J) : Mˣ).val = (((e (x⁻¹) : J) : Mˣ) : M)
  rw [map_inv]

private theorem skewProjection_adjoint (g : J) (X : M) :
    skewProjection D C ((g.val : M) * X * ((g.val⁻¹ : Mˣ) : M)) =
      (h𝔧).adjoint g (skewProjection D C X) := by
  obtain ⟨x, rfl⟩ := (e).surjective g
  apply Subtype.ext
  rw [IsExpLieAlgebra.adjoint_val, matrixEquiv_inv_val, skewProjection_val, skewProjection_val]
  change (2 : ℝ)⁻¹ • (ρ x * X * ρ x⁻¹ - τ (ρ x * X * ρ x⁻¹)) =
    ρ x * ((2 : ℝ)⁻¹ • (X - τ X)) * ρ x⁻¹
  rw [involution_conjugation D C, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]

/-- Diagonal adjoint actions on the ambient Harris matrices give local
conjugacy coordinates on the norm-one group. -/
def HarrisNormOneDiagonalConjugationCoordinatesStatement {ι : Type*} [Fintype ι] : Prop :=
  ∀ (a : ℝ → G₁) (g : G₁) (B : M ≃ₗ[ℝ] (ι → ℂ)) (k : ι → ℤ) (c : ι → ℂ),
    (∀ j, c j ≠ 0) →
    (∀ t X j, B (ρ (a t) * X * ρ (a t)⁻¹) j = (Real.exp ((k j : ℝ) * t) : ℂ) * B X j) →
    (∀ X j, B (ρ g⁻¹ * X * ρ g) j = c j * B X j) →
    ∃ (L : 𝔧 →L[ℝ] 𝔧) (i : OpenPartialHomeomorph (ℝ × 𝔧) (ℝ × G₁)),
      (∀ X, ρ g⁻¹ * (L X : M) * ρ g = L X) ∧
      (∀ t X, ρ (a t) * (L X : M) * ρ (a t)⁻¹ = L X) ∧
      (0 : ℝ × 𝔧) ∈ i.source ∧ (0, g) ∈ i.target ∧
      ∀ p ∈ i.source, (i p).1 = p.1 ∧ ∀ t, p.1 = Real.exp (-t) →
        IsConj (a t * (g * (e).symm ((h𝔧).expG (L p.2)))) (a t * (i p).2)

theorem harrisNormOneDiagonalConjugationCoordinates {ι : Type*} [Fintype ι] :
    HarrisNormOneDiagonalConjugationCoordinatesStatement D C (ι := ι) := by
  intro a g B k c hc ha hg
  obtain ⟨L, i, hLg, hLa, hi₀, hig, hi⟩ :=
    (h𝔧).diagonalConjugationCoordinates (fun t => e (a t)) (e g) B k c (skewProjection D C)
      (skewProjection_inclusion D C) hc (fun t => skewProjection_adjoint D C (e (a t)))
      (skewProjection_adjoint D C (e g)⁻¹) (by
        intro t X j
        change B (((e (a t)).val : M) * X * (((e (a t)).val⁻¹ : Mˣ) : M)) j = _
        rw [matrixEquiv_inv_val]
        exact ha t X j) (by
        intro X j
        rw [← map_inv]
        change B (((e g⁻¹).val : M) * X * (((e g⁻¹).val⁻¹ : Mˣ) : M)) j = _
        rw [matrixEquiv_inv_val, inv_inv]
        exact hg X j)
  let H := (Homeomorph.refl ℝ).prodCongr (e).symm.toHomeomorph
  refine ⟨L, i.transHomeomorph H, ?_, ?_, hi₀, hig, ?_⟩
  · intro X
    have h := congrArg (fun Y : 𝔧 => (Y : M)) (hLg X)
    change ((h𝔧).adjoint (e g)⁻¹ (L X) : M) = (L X : M) at h
    rw [IsExpLieAlgebra.adjoint_val, ← map_inv, matrixEquiv_inv_val, inv_inv] at h
    exact h
  · intro t X
    have h := congrArg (fun Y : 𝔧 => (Y : M)) (hLa t X)
    change ((h𝔧).adjoint (e (a t)) (L X) : M) = (L X : M) at h
    rw [IsExpLieAlgebra.adjoint_val, matrixEquiv_inv_val] at h
    exact h
  · intro p hp
    obtain ⟨hs, hp⟩ := hi p hp
    refine ⟨hs, fun t ht => ?_⟩
    have h := (e).symm.toMulEquiv.toMonoidHom.map_isConj (hp t ht)
    change IsConj ((e).symm (e (a t) * (e g * (h𝔧).expG (L p.2))))
      ((e).symm (e (a t) * (i p).2)) at h
    change IsConj (a t * (g * (e).symm ((h𝔧).expG (L p.2))))
      (a t * (e).symm (i p).2)
    simpa only [map_mul, ContinuousMulEquiv.symm_apply_apply] using h

end Langlands.Shimura.KottwitzReal
