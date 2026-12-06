import Langlands.Geometry.Manifold.LinearLieGroup.SemisimpleConjugationCoordinates
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerHaar

/-! Real conjugation coordinates on the Harris norm-one section. -/

noncomputable section

open Algebra NumberField Langlands.LinearAlgebra Langlands.LinearLieGroup Langlands.TraceFormula Set Topology
open scoped Classical Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
local notation "H" => sliceCentralizer D (1 : G)
local notation "J" => (normOneSubgroupMatrixUnit D C H).range
local notation "L" => sliceCentralizerMatrixLie D C (1 : G)

private def centralizerOneEquiv : H ≃ₜ* G₁ where
  toFun x := x.val
  invFun x := ⟨x, (mem_sliceCentralizer_iff_commute D).mpr (Commute.one_right x.val)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- The Harris norm-one section in matrix units, including its multiplier coordinate. -/
def harrisNormOneMatrixRangeEquiv : G₁ ≃ₜ* J :=
  (centralizerOneEquiv D).symm.trans
    (normOneSubgroupMatrixEquiv D C H (isClosed_sliceCentralizer D 1))

@[simp] theorem harrisNormOneMatrixRangeEquiv_val (g : G₁) :
    (harrisNormOneMatrixRangeEquiv D C g).val.val =
      (pointMatrices D C g.val, (multiplier σ g.val : ℝ)) := rfl

/-- The exponential Lie model on the Harris norm-one matrix group. -/
theorem harrisNormOneMatrixExp : IsExpLieAlgebra J L :=
  normOneSubgroupMatrix_isExpLieAlgebra D C H (isClosed_sliceCentralizer D 1)

local notation "e" => harrisNormOneMatrixRangeEquiv D C
local notation "h" => harrisNormOneMatrixExp D C
local notation:max "d" g:max => (h).adjointDifference (e g)
local notation:max "K" g:max => LinearMap.ker (d g)

private theorem mem_ker_harris_adjointDifference (g : G₁) (X : L) :
    X ∈ K g ↔ Commute X.val.1 (pointMatrices D C g.val) := by
  let j := e g
  let u := j.val
  change ((h).adjoint j⁻¹ (X : L) - X = 0) ↔ _
  rw [sub_eq_zero, ← Subtype.coe_inj, (h).adjoint_val]
  change (u⁻¹ : (M × ℝ)ˣ).val * (X : M × ℝ) * u.val = X.val ↔ _
  have he : u.val.1 = pointMatrices D C g.val := rfl
  rw [← he]
  constructor
  · intro hx
    have hl := congrArg (fun Y : M × ℝ => u.val * Y) hx
    have hc : X.val * u.val = u.val * X.val := by
      simpa only [← mul_assoc, Units.mul_inv, one_mul] using hl
    exact congrArg Prod.fst hc
  · intro hx
    have hc : X.val * u.val = u.val * X.val :=
      Prod.ext hx.eq (mul_comm _ _)
    rw [mul_assoc, hc, ← mul_assoc, Units.inv_mul, one_mul]

/-- The fixed Lie directions in the conjugation chart are the Lie algebra of the
matrix centralizer. -/
def harrisFixedLieEquiv (g : G₁) : K g ≃ₗ[ℝ] sliceCentralizerMatrixLie D C g.val where
  toFun X := ⟨X.val.val, by
    obtain ⟨h0, hs, _⟩ := (mem_sliceCentralizerMatrixLie_iff D C 1 X.val.val).mp X.val.property
    exact (mem_sliceCentralizerMatrixLie_iff D C g.val X.val.val).mpr
      ⟨h0, hs, (mem_ker_harris_adjointDifference D C g X.val).mp X.property⟩⟩
  invFun X := by
    obtain ⟨h0, hs, hc⟩ := (mem_sliceCentralizerMatrixLie_iff D C g.val X.val).mp X.property
    have hX : X.val ∈ L := by
      refine (mem_sliceCentralizerMatrixLie_iff D C 1 X.val).mpr ⟨h0, hs, ?_⟩
      rw [show pointMatrices D C (1 : G) = 1 from (D.realMatrixEquiv C).map_one]
      exact Commute.one_right _
    exact ⟨⟨X.val, hX⟩, (mem_ker_harris_adjointDifference D C g ⟨X.val, hX⟩).mpr hc⟩
  left_inv X := Subtype.ext (Subtype.ext rfl)
  right_inv X := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private def normOneTrace : LinearMap.BilinForm ℝ L :=
  let m := (LinearMap.fst ℝ M ℝ).comp (L).subtype
  productMatrixTraceForm.comp m m

private theorem harrisAdjointDifference_isCompl (g : G₁) (hg : IsSemisimple D C g.val) :
    IsCompl (LinearMap.range (d g)) (K g) := by
  let B := normOneTrace D C
  let j := e g
  have hB (X Y : L) : B ((h).adjoint j⁻¹ X) ((h).adjoint j⁻¹ Y) = B X Y := by
    change productMatrixTraceForm ((h).adjoint j⁻¹ X).val.1 ((h).adjoint j⁻¹ Y).val.1 =
      productMatrixTraceForm X.val.1 Y.val.1
    rw [(h).adjoint_val, (h).adjoint_val]
    exact productMatrixTraceForm_units_conj (MulEquiv.prodUnits (j⁻¹).val).1 X.val.1 Y.val.1
  let V := skewCommutant (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished)
    (pointMatrices D C g.val)
  let f : K g ≃ₗ[ℝ] V := (harrisFixedLieEquiv D C g).trans (sliceCentralizerLieEquiv D C g.val)
  let u : Mˣ := (MulEquiv.prodUnits j.val).1
  have hU : u.val = pointMatrices D C g.val := rfl
  have hTr : (productMatrixTraceForm.restrict V).Nondegenerate := by
    change (productMatrixTraceForm.restrict
      (skewCommutant (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished)
        (pointMatrices D C g.val))).Nondegenerate
    rw [← hU]
    exact productMatrixTraceForm_nondegenerate_skewCommutant
      (fun τ => if τ = C.distinguished then n - 1 else n) u (multiplier σ g.val) hg
      (hU.symm ▸ pointMatrices_similitude D C g.val)
  have hK : (B.restrict (K g)).Nondegenerate := hTr.congr f.symm
  exact fixedSpaceBilinearSplitting ((h).adjoint j⁻¹) B hB hK

/-- At a semisimple norm-one point, the real conjugation slice gives local coordinates
on the Harris norm-one section. -/
def HarrisShelstadSemisimpleConjugationCoordinatesStatement : Prop :=
  ∀ (g : G₁), IsSemisimple D C g.val →
    ∃ c : OpenPartialHomeomorph (LinearMap.range (d g) × K g) G₁,
      0 ∈ c.source ∧ EqOn c ((e).symm ∘ (h).conjugationSlice (e g)) c.source

theorem harrisShelstadSemisimpleConjugationCoordinates :
    HarrisShelstadSemisimpleConjugationCoordinatesStatement D C := by
  intro g hg
  obtain ⟨c, h0, hc⟩ := (h).semisimpleConjugationCoordinates (e g)
    (harrisAdjointDifference_isCompl D C g hg)
  exact ⟨c.trans (e).symm.toHomeomorph.toOpenPartialHomeomorph, ⟨h0, mem_univ _⟩, fun x hx =>
    congrArg (e).symm (hc hx.1)⟩

end Langlands.Shimura.KottwitzReal
