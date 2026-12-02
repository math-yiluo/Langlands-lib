import Langlands.Cohomology.EtaleSmoothProperInertia.StrictlyLocalPullback
import Langlands.Cohomology.EtaleSmoothProperInertia.LiftLocallyConstant
import Langlands.Cohomology.HarrisCMCohomology.FinitenessReduction
import Langlands.Shimura.PEL.HarrisTaylorCMEllAdicGaloisCohomology

/-! # Torsion étale cohomology of the Harris CM levels after complex base change -/

noncomputable section

universe wS wT wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Cohomology Langlands.Geometry
open Langlands.Cohomology.EtaleSmoothProperInertia

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

set_option hygiene false in
local notation "geometricOver" => cmGeometricOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

/-- The extension of the geometric tower from `F̄` to `ℂ` along `φ`. -/
def cmHarrisComplexOverTower (φ : AlgebraicClosure F →+* ℂ) :
    SmallCMLevel D ⥤ Over (Spec (.of ℂ)) :=
  geometricOver ⋙ Over.pullback (Spec.map (CommRingCat.ofHom φ))

variable (φ : AlgebraicClosure F →+* ℂ)

set_option hygiene false in
local notation "complexOver" => cmHarrisComplexOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ

variable (U : SmallCMLevel D)

set_option hygiene false in
local notation "Xbar" => ((geometricOver).obj U).left
set_option hygiene false in
local notation "Xcomplex" => ((complexOver).obj U).left

/-- The projection from the complex level to its geometric level over `F̄`. -/
def cmHarrisComplexProjectionToGeometric : Xcomplex ⟶ Xbar :=
  pullback.fst ((geometricOver).obj U).hom (Spec.map (CommRingCat.ofHom φ))

set_option hygiene false in
local notation "pr" => cmHarrisComplexProjectionToGeometric D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ U

/-- The projection and the structure morphisms form the base-change square. -/
theorem cmHarrisComplexLevel_isPullback :
    IsPullback ((complexOver).obj U).hom pr (Spec.map (CommRingCat.ofHom φ))
      ((geometricOver).obj U).hom :=
  (IsPullback.of_hasPullback ((geometricOver).obj U).hom
    (Spec.map (CommRingCat.ofHom φ))).flip

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

set_option hygiene false in
local notation "R" => HarrisCoefficientIntegers K p
set_option hygiene false in
local notation "m" => harrisCoefficientPrime p
set_option hygiene false in
local notation "hm" => harrisCoefficientPrime_ne_zero p
set_option hygiene false in
local notation "system" => cmHarrisGeometricCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  existence geometry hRigid

variable [HasDerivedCategory.{wS} (EtaleDerivedSections.ModuleSheaf Xbar R)]
  [HasDerivedCategory.{wT} (EtaleDerivedSections.ModuleSheaf Xcomplex R)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} R)]

set_option maxHeartbeats 800000 in
/-- Étale pullback along `X_ℂ → X̄_U` identifies the torsion cohomology diagrams,
including all coefficient reductions. -/
def cmHarrisComplexTorsionCohomologyIso (i : ℕ) :
    system ⋙ EtaleDerivedSections.cohomology Xbar R i ≅
      (system ⋙ EtaleInverseImage.inverseImage pr R) ⋙
        EtaleDerivedSections.cohomology Xcomplex R i := by
  let pullbackMap := EtaleDerivedGlobalPullback.cohomologyPullback pr R i
  haveI : IsStrictlyHenselianLocalRing (AlgebraicClosure F) :=
    IsStrictlyHenselianLocalRing.of_isSepClosed _
  have hr (r : ℕᵒᵖ) : IsIso (pullbackMap.app ((system).obj r)) := by
    apply (ConcreteCategory.isIso_iff_bijective _).2
    have hN : m ^ r.unop ≠ 0 := pow_ne_zero _ hm
    have hunit : IsUnit ((m ^ r.unop : ℕ) : Γ(Spec (.of (AlgebraicClosure F)), ⊤)) := by
      have h := (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hN :
        ((m ^ r.unop : ℕ) : AlgebraicClosure F) ≠ 0)).map
        (Scheme.ΓSpecIso (.of (AlgebraicClosure F))).inv.hom
      simpa only [map_natCast] using h
    exact bijective_cohomologyPullback_app_of_smooth_of_isProper
      (AlgebraicClosure F) ((geometricOver).obj U).hom
      (cmHarrisComplexLevel_isPullback D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q φ U) _ hN hunit R ((system).obj r)
      (cmHarrisGeometricCoefficientSystem_powSMul_eq_zero D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
        existence geometry hRigid r.unop)
      (isSetFLC_sheafLift R _
        (HarrisCMCohomology.cmHarrisGeometricCoefficientSystem_isFiniteLocallyConstant D C
          preservation composition unitCoherence associativity comparison symmetry stability
          square universality dualityNaturality polarizationStability compatibility h htor q U ρ p
          m hm existence geometry hRigid r)) i
  let η := Functor.whiskerLeft system pullbackMap
  haveI (r : ℕᵒᵖ) : IsIso (η.app r) := hr r
  haveI : IsIso η := NatIso.isIso_of_isIso_app η
  exact asIso η ≪≫ (Functor.associator _ _ _).symm

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
