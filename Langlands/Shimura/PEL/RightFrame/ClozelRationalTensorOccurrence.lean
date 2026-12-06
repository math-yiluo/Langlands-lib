import Langlands.Shimura.PEL.RightFrame.ClozelRationalTensorModel
import Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeOccurrenceStatement
import Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeRationalTransport
import Langlands.Shimura.Unitary.ClozelCMScalarAlgebraicity

/-! # Cohomological occurrence from the rational model of the similitude factor -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry MeasureTheory _root_.Algebra
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

attribute [local instance 100] LieRing.ofAssociativeRing

open AlgebraInvolution Langlands.Global Langlands.GroupScheme RestrictionSplitCentre AdelicGroupPoints
open Langlands.Cohomology (baseChangeRepresentation)
open Langlands.Shimura.HarrisClozel (admissible_and_irreducible_of_complexModel
  intertwinerOfComplexModel intertwinerOfComplexModel_ne_zero)

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {hG : IsConnectedReductive D.rationalGroupScheme}
  {hU : IsConnectedReductive D.rationalUnitaryGroupScheme}
  {T₀ : Subrepresentation (canonicalL2RightAction ℚ D.rationalUnitaryGroupScheme
    centralSplitTorusCharacter.{0} hU)}

section Model

variable {D C} {Q : D.ClozelSimilitudeTensorRealization C hG hU T₀}
  (M : ClozelRationalTensorModel D C Q)

private local instance : Algebra M.fieldCarrier ℂ := M.embedding.toAlgebra

local notation "St" => Q.factors.multiplierTwist Q.exponent
local notation "X" => (St).archimedean
local notation "K" => M.fieldCarrier
local notation "Vℂ" => ℂ ⊗[K] M.finiteCarrier
local notation "T" => D.clozelMultiplierTwistAutomorphicForms C Q.exponent
local notation "e" => TensorProduct.congr (LinearEquiv.refl ℂ X) M.finiteComparison

/-- Realize the archimedean module tensored with the complexification of the
rational finite factor as automorphic forms. -/
def ClozelRationalTensorModel.automorphicRealization :
    X ⊗[ℂ] Vℂ →ₗ[ℂ] D.automorphicForms C :=
  T ∘ₗ Q.joint.toForms ∘ₗ (St).realization.toLinearMap ∘ₗ (e).toLinearMap

set_option maxHeartbeats 2300000 in
/-- The rational finite factor is cohomological in the middle degree. -/
theorem ClozelRationalTensorModel.isCohomologicalAutomorphicFinitePart :
    D.IsCohomologicalAutomorphicFinitePart C M.embedding M.finiteAction M.coefficient r := by
  let Ψ := M.automorphicRealization
  have hΨ : Function.Injective Ψ :=
    (D.clozelMultiplierTwistAutomorphicForms_injective C Q.exponent).comp
      (Q.joint.injective.comp ((St).realization.injective.comp (e).injective))
  refine ⟨X, _, _, (St).compactAction, (St).lieAction, (St).isGKModule,
    (St).archimedeanIrreducible, ⟨Ψ, hΨ, ?_, ?_, ?_⟩, M.middleCohomology⟩
  · intro k
    apply TensorProduct.ext'
    intro x v
    change Ψ ((St).compactAction k x ⊗ₜ[ℂ] v) =
      D.automorphicKAction C k (Ψ (x ⊗ₜ[ℂ] v))
    have h := (St).intertwinesCompact k (x ⊗ₜ[ℂ] M.finiteComparison v)
    simpa only [Ψ, ClozelRationalTensorModel.automorphicRealization, LinearMap.comp_apply,
      LinearEquiv.coe_coe, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      LinearMap.rTensor_tmul] using h
  · intro y
    apply TensorProduct.ext'
    intro x v
    change Ψ ((St).lieAction y x ⊗ₜ[ℂ] v) =
      D.automorphicLie C y (Ψ (x ⊗ₜ[ℂ] v))
    have h := (St).intertwinesLie y (x ⊗ₜ[ℂ] M.finiteComparison v)
    simpa only [Ψ, ClozelRationalTensorModel.automorphicRealization, LinearMap.comp_apply,
      LinearEquiv.coe_coe, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      LinearMap.rTensor_tmul] using h
  · intro g
    apply TensorProduct.ext'
    intro x v
    change Ψ (x ⊗ₜ[ℂ] (M.finiteAction g).baseChange ℂ v) =
      D.automorphicFiniteAction C g (Ψ (x ⊗ₜ[ℂ] v))
    have h := (St).intertwinesFinite g (x ⊗ₜ[ℂ] M.finiteComparison v)
    have hv : M.finiteComparison ((M.finiteAction g).baseChange ℂ v) =
        (St).finiteAction g (M.finiteComparison v) := LinearMap.congr_fun (M.intertwinesFinite g) v
    simpa only [Ψ, ClozelRationalTensorModel.automorphicRealization, LinearMap.comp_apply,
      LinearEquiv.coe_coe, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      LinearMap.lTensor_tmul, hv] using h

set_option maxHeartbeats 1300000 in
/-- The algebraic CM scalar character acts on the complexification of the rational factor. -/
theorem ClozelRationalTensorModel.cmCentralCharacter_action
    (u : Langlands.Global.FinitePlace L) (y : (FiniteCompletion L u)ˣ) (v : M.finiteCarrier) :
    (1 : ℂ) ⊗ₜ[K] M.finiteAction
      (D.adelicPointsContinuousEquiv (D.clozelCMScalarIdeles L (finiteIdeleInclusion L u y))).2 v =
        ((Q.cmCentralCharacter L).finiteComponent u y : ℂ) • ((1 : ℂ) ⊗ₜ[K] v) := by
  let g := (D.adelicPointsContinuousEquiv (D.clozelCMScalarIdeles L
    (finiteIdeleInclusion L u y))).2
  apply M.finiteComparison.injective
  let w : Vℂ := (1 : ℂ) ⊗ₜ[K] v
  change M.finiteComparison ((M.finiteAction g).baseChange ℂ w) =
    M.finiteComparison (((Q.cmCentralCharacter L).finiteComponent u y : ℂ) • w)
  have hv : M.finiteComparison ((M.finiteAction g).baseChange ℂ w) =
      (St).finiteAction g (M.finiteComparison w) := LinearMap.congr_fun (M.intertwinesFinite g) w
  rw [hv, map_smul]
  exact Q.multiplierTwist_finiteAction_cmScalar_local L u y (M.finiteComparison w)

local notation "U" => D.rationalUnitaryGroupScheme
local notation "incU" => unitaryFiniteAdelicInclusion D

set_option maxHeartbeats 1600000 in
private theorem nonzero_twistedUnitaryIntertwiner
    (Q : D.ClozelSimilitudeTensorRealization C hG hU T₀) :
    ∃ R : Representation.IntertwiningMap
        ((Q.factors.multiplierTwist Q.exponent).finiteAction.comp incU)
        (T₀.toRepresentation.comp (ofFinite ℚ U).toMonoidHom), R ≠ 0 := by
  have he : (Q.factors.multiplierTwist Q.exponent).finiteAction.comp incU =
      Q.factors.finiteAction.comp incU := by
    apply MonoidHom.ext
    intro u
    have hχ := CentralSimpleUnitaryData.clozelFiniteMultiplierCharacter_unitary (D₀ := D) Q.exponent u
    calc
      _ = (D.clozelFiniteMultiplierCharacter Q.exponent (incU u) : ℂ) •
          Q.factors.finiteAction (incU u) := rfl
      _ = (1 : ℂ) • Q.factors.finiteAction (incU u) :=
        congrArg (fun c : ℂˣ => (c : ℂ) • Q.factors.finiteAction (incU u)) hχ
      _ = _ := one_smul ℂ _
  rw [he]
  exact ⟨Q.finiteIntertwiner, Q.finiteIntertwiner_ne_zero⟩

set_option maxHeartbeats 1100000 in
private theorem nonzero_rationalUnitaryIntertwiner :
    ∃ R : Representation.IntertwiningMap
        ((baseChangeRepresentation ℂ M.finiteAction).comp incU)
        (T₀.toRepresentation.comp (ofFinite ℚ U).toMonoidHom), R ≠ 0 := by
  obtain ⟨R, hR⟩ := nonzero_twistedUnitaryIntertwiner Q
  exact ⟨intertwinerOfComplexModel M.finiteComparison M.intertwinesFinite R,
    intertwinerOfComplexModel_ne_zero M.finiteComparison M.intertwinesFinite R hR⟩

end Model

set_option maxHeartbeats 2700000 in
/-- The coefficient, constituent-uniqueness, and rationality propositions imply
the rational cohomological similitude occurrence. -/
theorem clozelSimilitudeOccurrence_of_coefficient_uniqueness_rationality
    (hCoeff : ClozelRationalCoefficientStatement D C)
    (hUnique : D.ClosedIrreducibleArchimedeanConstituentUniquenessStatement C)
    (hRat : D.SimilitudeCohomologicalRationalityStatement C) :
    ClozelSimilitudeOccurrenceStatement D C := by
  intro hD hpos hCST hU T₀ hT₀ wt hwt hcoh
  let hG := D.rationalGroupScheme_isConnectedReductive C
  obtain ⟨Q⟩ := D.exists_clozelSimilitudeTensorRealization C hD hpos hG hU T₀ hT₀
  obtain ⟨M⟩ := exists_clozelRationalTensorModel D C Q hCoeff hUnique hRat hD hpos hT₀ hwt hcoh
  let : Algebra M.fieldCarrier ℂ := M.embedding.toAlgebra
  let S := Q.factors.multiplierTwist Q.exponent
  obtain ⟨hAdmissible, hIrreducible⟩ :=
    admissible_and_irreducible_of_complexModel M.finiteAction S.finiteAction
      M.finiteComparison M.intertwinesFinite S.finiteIrreducible S.finiteAdmissible
  refine ⟨M.fieldCarrier, M.fieldInstance, M.numberFieldInstance, M.embedding,
    M.finiteCarrier, M.finiteAddCommGroup, M.finiteModule, M.finiteAction,
    M.coefficientCarrier, M.coefficientAddCommGroup, M.coefficientModule, M.coefficientFinite,
    M.coefficient, hAdmissible, hIrreducible, M.absoluteIrreducible, M.regular,
    M.isCohomologicalAutomorphicFinitePart, ⟨Q.cmCentralCharacter L,
      Q.isAlgebraic_cmCentralCharacter L, M.cmCentralCharacter_action⟩, ?_⟩
  obtain ⟨R, hR⟩ := nonzero_rationalUnitaryIntertwiner M
  rintro p inst πp πaway ⟨equiv⟩
  exact nonzero_unitaryLocalIntertwiningMap_of_finite D M.finiteAction T₀.toRepresentation
    R hR p πp πaway equiv

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
