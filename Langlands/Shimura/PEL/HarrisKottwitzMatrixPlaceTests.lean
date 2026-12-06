import Langlands.Shimura.PEL.HarrisKottwitzMatrixPacket
import Langlands.Representation.Archimedean.DiagonalEnvelopingFactors
import Langlands.Algebra.EnvelopingCenterQuotients

/-! # Placewise character tests for the Harris matrix packet -/

noncomputable section

open NumberField Algebra MeasureTheory Langlands.Algebra Langlands.Archimedean
open Langlands.Archimedean.Kostant
open scoped Classical

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

section InfinitesimalCharacter

variable (n : ℕ) (I : Type u) [DecidableEq I]

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "L₁" => HarrisUnitaryLieAlgebra n I
local notation "revM" => (Matrix.reindexAlgEquiv ℂ ℂ (Fin.revPerm (n := n))).toLieEquiv

/-- Inclusion of the matrix factor at `i`, with indices reversed for the lower
Verma convention. -/
def harrisMatrixPlaceLie (i : I) : M →ₗ⁅ℂ⁆ L₁ :=
  (matrixFactorLieInclusion (fun _ : I => n) i).comp (revM).toLieHom

private theorem lift_harrisMatrixPlaceLie {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ξ : L₁ →ₗ⁅ℂ⁆ Module.End ℂ V) (i : I) (z : VermaGL.center n) :
    UniversalEnvelopingAlgebra.lift ℂ (ξ.comp (harrisMatrixPlaceLie n I i)) z =
      UniversalEnvelopingAlgebra.lift ℂ ξ
        (matrixFactorCenterInclusion (fun _ : I => n) i
          (LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping (revM)) z)).val := by
  have hlift : UniversalEnvelopingAlgebra.lift ℂ (ξ.comp (harrisMatrixPlaceLie n I i)) =
      (UniversalEnvelopingAlgebra.lift ℂ ξ).comp
        (LieEnvelopingEquiv.map (harrisMatrixPlaceLie n I i)) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
      LieEnvelopingEquiv.map_generator, UniversalEnvelopingAlgebra.lift_ι_apply]
  rw [hlift, AlgHom.comp_apply]
  change UniversalEnvelopingAlgebra.lift ℂ ξ
      (LieEnvelopingEquiv.map (harrisMatrixPlaceLie n I i) z.val) =
    UniversalEnvelopingAlgebra.lift ℂ ξ
      (((LieEnvelopingEquiv.map (matrixFactorLieInclusion (fun _ : I => n) i)).comp
        (LieEnvelopingEquiv.map (revM).toLieHom)) z.val)
  rw [LieEnvelopingEquiv.map_comp]
  rfl

theorem hasCommonInfinitesimalCharacter_harrisMatrixPlace
    {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {ξ : L₁ →ₗ⁅ℂ⁆ Module.End ℂ V} {ξ' : L₁ →ₗ⁅ℂ⁆ Module.End ℂ V'}
    (hξ : HasCommonInfinitesimalCharacter ξ ξ') (i : I) :
    HasCommonInfinitesimalCharacter (ξ.comp (harrisMatrixPlaceLie n I i))
      (ξ'.comp (harrisMatrixPlaceLie n I i)) := by
  intro z
  simpa only [lift_harrisMatrixPlaceLie] using hξ
    (matrixFactorCenterInclusion (fun _ : I => n) i
      (LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping (revM)) z))

end InfinitesimalCharacter

section Centre

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "S" => I → Matrix (Fin n) (Fin n) ℂ
local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "Z₁" => (Subgroup.center G ⊓ normOne σ : Subgroup G)

theorem harrisNormOneMatrixCenterEquiv_spec (hr : 3 ≤ n ∨ ∃ i, i ≠ d)
    (z : Subgroup.center U) :
    ∃ z₀ : Subgroup.center G, multiplier σ z₀.val = 1 ∧
      pointMatrices D C z₀.val = (z.val.val : S) ∧
      ∀ χ : Subgroup.center G →* ℂˣ, harrisNormOneMatrixCentralCharacter D C hr χ z = χ z₀ := by
  let z₁ : Z₁ := harrisNormOneMatrixCenterEquiv D C hr z
  let z₀ : Subgroup.center G := ⟨z₁.val, z₁.property.1⟩
  refine ⟨z₀, ?_, ?_, fun _ => rfl⟩
  · have hz : z₀.val ∈ normOne σ := z₁.property.2
    have hker : z₀.val ∈ ((σ).baseChange ℝ).multiplier.ker :=
      D.normOne_eq_multiplierKer C hr ▸ hz
    exact hker
  · let g : G₁ := (harrisNormOneMatrixChart D C hr).symm z.val
    have hg : harrisNormOneGroupChart D C hr g = z.val :=
      (harrisNormOneMatrixChart D C hr).apply_symm_apply z.val
    have hc := harrisNormOneGroupChart_inclusion D C hr g
    rw [hg] at hc
    exact (congrArg (fun x : HarrisRealGroup n I d => (x.val.1 : S)) hc).symm

/-- A member of the matrix packet has the prescribed infinitesimal character on
each reversed matrix factor. Every point of the matrix centre lifts to a real
central multiplier-one point with the same matrices and character values. -/
def HarrisMatrixPlaceTestsStatement (hr : 3 ≤ n ∨ ∃ i, i ≠ d) : Prop :=
  (∀ {V : Type a} [AddCommGroup V] [Module ℂ V] {μ : Measure U}
      {η : Subgroup.center U →* ℂˣ} {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V}
      {R : HarrisMatrixRealRepresentation.{u,h} n I d},
    IsHarrisMatrixPacketMember n I d μ η ξ R → ∀ i : I,
      HasCommonInfinitesimalCharacter (ξ.comp (harrisMatrixPlaceLie n I i))
        (R.lie.comp (harrisMatrixPlaceLie n I i))) ∧
  (∀ z : Subgroup.center U, ∃ z₀ : Subgroup.center G, multiplier σ z₀.val = 1 ∧
    pointMatrices D C z₀.val = (z.val.val : S) ∧
    ∀ χ : Subgroup.center G →* ℂˣ, harrisNormOneMatrixCentralCharacter D C hr χ z = χ z₀)

theorem harrisMatrixPlaceTests (hr : 3 ≤ n ∨ ∃ i, i ≠ d) :
    HarrisMatrixPlaceTestsStatement.{u,v,w,a,h} D C hr :=
  ⟨fun hR i => hasCommonInfinitesimalCharacter_harrisMatrixPlace n I hR.2.2 i,
    harrisNormOneMatrixCenterEquiv_spec D C hr⟩

end Centre

end Langlands.Shimura.KottwitzReal
