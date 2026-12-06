import Langlands.Shimura.PEL.HarrisTaylorCMGoodReductionModelsModel
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientExtension

/-! # Smooth proper models with the full Harris torsion coefficient system -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Cohomology EtaleInverseImage
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.FiniteEtale

open EtaleDerivedSections Langlands.Shimura.PEL.HarrisKottwitz

/-- A smooth proper trait model of a number-field scheme with a compatible
extension of an inverse system of torsion coefficients. -/
structure CMHarrisCoefficientModel {F : Type} [Field F] [NumberField F]
    (v : Global.FinitePlace F) (Y : Over (Spec (.of F))) {R : Type} [CommRing R]
    (D : ℕᵒᵖ ⥤ ModuleSheaf Y.left R) where
  model : Over (Spec (.of (CMIntegralTraitRing v)))
  genericInclusion : Y.left ⟶ model.left
  smooth : Smooth model.hom
  proper : IsProper model.hom
  genericPullback : IsPullback genericInclusion Y.hom model.hom (cmIntegralTraitGenericMap v)
  coefficients : ℕᵒᵖ ⥤ ModuleSheaf model.left R
  finiteLocallyConstant : ∀ r, IsFiniteLocallyConstantEtaleSheaf (coefficients.obj r)
  annihilator : ℕᵒᵖ → ℕ
  annihilated : ∀ r, annihilator r • 𝟙 (coefficients.obj r) = 0
  annihilator_notMem : ∀ r, (annihilator r : 𝓞 F) ∉ v.asIdeal
  genericComparison : coefficients ⋙ inverseImage genericInclusion R ≅ D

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

local notation "component" => componentCMBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "representativeAt" => cmUniversalRepresentative D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

set_option hygiene false in
local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})

variable (U : SmallCMLevel D)
  (hRigid : CMGeometricCoarseRigidity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h htor U.obj)

local notation "levelOver" => (representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen).obj U

local notation "coefficientSystem(" ℓ ")" => cmHarrisCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ
  (harrisCoefficientPrime ℓ) (harrisCoefficientPrime_ne_zero ℓ) existence geometry hRigid

/-- At a place `v` above the rational prime `p` and for a coefficient prime
`ℓ ≠ p`, smooth proper models over the trait at `v` of the components, each
carrying the representative abelian scheme, give a model of the entire torsion
coefficient diagram at the level. -/
theorem cmHarrisCoefficientModel_of_componentModels {p : Global.FinitePlace ℚ}
    (v : FinitePlacesAbove F p) (ℓ : Global.FinitePlace ℚ) (hℓ : ℓ ≠ p)
    (hcomp : letI := auxiliaryStarRing D C
      ∀ c : _root_.ConnectedComponents ((chosen) U).base.obj.left,
      ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (CMIntegralTraitRing v.1)))
        (j : (component ((chosen) U).base c).obj.left ⟶ 𝒳) (B : AbelianScheme 𝒳),
        Smooth f ∧ IsProper f ∧
          IsPullback j (component ((chosen) U).base c).obj.hom f (cmIntegralTraitGenericMap v.1) ∧
          Nonempty ((baseChange j).obj B ≅ (representativeAt ((chosen) U) c).1.actionObj.abelianScheme)) :
    Nonempty (CMHarrisCoefficientModel v.1 levelOver coefficientSystem(ℓ)) := by
  let := auxiliaryStarRing D C
  have := cmLevelRepresentation_finite_connectedComponents D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor ((chosen) U)
  choose 𝒳 f j B hsm hpr hpb hB using hcomp
  let hX := componentCoproductIsColimit ((chosen) U).base.obj.left
  let jtot := coproductModelMap hX j
  let ftot := Sigma.desc f
  have hptot : IsPullback jtot (levelOver).hom ftot (cmIntegralTraitGenericMap v.1) :=
    isPullback_coproductModelMap hX j ((chosen) U).base.obj.hom _ f hpb
  have hsmTot : Smooth ftot := FiniteCoproduct.smooth_sigmaDesc 𝒳 f hsm
  have hv : ∀ n : ℕ,
      (((Rat.HeightOneSpectrum.primesEquiv ℓ).val ^ n : ℕ) : 𝓞 F) ∉ v.1.asIdeal :=
    Global.natCast_pow_not_mem_of_liesOver hℓ (Rat.HeightOneSpectrum.prime_natGenerator ℓ)
      ((Global.natCast_mem_asIdeal_iff_natGenerator_dvd ℓ _).2 dvd_rfl) v.1 v.2
  have hstage (r : ℕᵒᵖ) :
      ∃ M : ModuleSheaf (∐ 𝒳) (HarrisCoefficientIntegers K ℓ),
        IsFiniteLocallyConstantEtaleSheaf M ∧ (harrisCoefficientPrime ℓ ^ r.unop) • 𝟙 M = 0 ∧
          Nonempty ((inverseImage jtot (HarrisCoefficientIntegers K ℓ)).obj M ≅
            (coefficientSystem(ℓ)).obj r) := by
    have hext (c : _root_.ConnectedComponents ((chosen) U).base.obj.left) :=
      haveI := hsm c
      exists_cmHarrisCoefficientTorsor_component_extension D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q ρ existence geometry U
        hRigid ℓ (harrisCoefficientPrime ℓ) (harrisCoefficientPrime_ne_zero ℓ) r.unop c hv
        (f c) (j c) (hpb c) (B c) (hB c).some
    choose T hT he using hext
    let P := cmHarrisCoefficientTorsor D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q U existence geometry hRigid ρ ℓ (harrisCoefficientPrime ℓ)
      (harrisCoefficientPrime_ne_zero ℓ) r.unop
    have : Finite (SmallCMResidualGroup D U (cmHarrisCoefficientLevel D ρ ℓ U
        (harrisCoefficientPrime ℓ) (harrisCoefficientPrime_ne_zero ℓ) r.unop)) := P.property.1
    have hTtot := sigmaTorsor_isFiniteGeometricTorsor T hT
    let a := sigmaComparison hX T j jtot (ι_coproductModelMap hX j) P.val (fun c => (he c).some)
    let M := (cmHarrisCoefficientDiagram D ρ ℓ U (harrisCoefficientPrime ℓ)
      (harrisCoefficientPrime_ne_zero ℓ)).action r
    have : Finite M.V := cmHarrisCoefficientDiagram_finite D ρ ℓ U (harrisCoefficientPrime ℓ)
      (harrisCoefficientPrime_ne_zero ℓ) r
    refine ⟨(etaleAssociatedFunctor (∐ 𝒳) (sigmaTorsor T)).obj M,
      etaleAssociated_isFiniteLocallyConstant (sigmaTorsor T) hTtot M,
      etaleAssociated_nsmul_id_eq_zero (sigmaTorsor T) M _ ?_,
      ⟨etaleAssociatedInverseImageIso _ jtot (sigmaTorsor T) hTtot P.val P.property a M⟩⟩
    exact Langlands.Coefficients.AdicSystem.powerReduction_nsmul_id_eq_zero
      (harrisCoefficientScalarIdeal K ℓ (harrisCoefficientPrime ℓ)) (harrisCoefficientPrime ℓ)
      (Ideal.mem_span_singleton_self _) r.unop _
  choose M hM hAnn he using hstage
  have : IsOpenImmersion jtot := isOpenImmersion_of_isPullback_trait ftot hptot
  have : IsLocallyNoetherian (∐ 𝒳) := isLocallyNoetherian_of_smooth_trait ftot
  have hN := hasNormalStalks_of_smooth_trait ftot
  have hj := TraitModel.dense_range_of_isPullback hptot
  let e (r : ℕᵒᵖ) := (he r).some
  refine ⟨⟨Over.mk ftot, jtot, hsmTot, FiniteCoproduct.isProper_sigmaDesc 𝒳 f hpr, hptot,
    finiteLocallyConstantDiagramExtension hN jtot hj coefficientSystem(ℓ) M hM e, hM,
    fun r => harrisCoefficientPrime ℓ ^ r.unop, hAnn, ?_,
    finiteLocallyConstantDiagramExtensionIso hN jtot hj coefficientSystem(ℓ) M hM e⟩⟩
  exact fun r => Global.natCast_pow_not_mem_of_liesOver hℓ (harrisCoefficientPrime_prime ℓ)
    (harrisCoefficientPrime_mem ℓ) v.1 v.2 r.unop

/-- At a fixed Harris level, outside a finite set of rational places the
full torsion diagram extends on a single smooth proper model for each place
of the reflex field and each coefficient prime away from that place. -/
theorem exists_cmHarrisCoefficientModel :
    ∃ S₀ : Finset (Global.FinitePlace ℚ), ∀ p : Global.FinitePlace ℚ, p ∉ S₀ →
      ∀ (v : FinitePlacesAbove F p) (ℓ : Global.FinitePlace ℚ), ℓ ≠ p →
        Nonempty (CMHarrisCoefficientModel v.1 levelOver coefficientSystem(ℓ)) := by
  let := auxiliaryStarRing D C
  have hmod (c : _root_.ConnectedComponents ((chosen) U).base.obj.left) := by
    obtain ⟨hsm, hpr⟩ := cmLevelRepresentation_component_smooth_proper D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor ((chosen) U) c
    exact exists_valuationSubringAtPrime_models numberFieldAbelianModel.{0} (component ((chosen) U).base c).obj
      (representativeAt ((chosen) U) c).1.actionObj.abelianScheme
  choose S hS using hmod
  have := cmLevelRepresentation_finite_connectedComponents D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor ((chosen) U)
  obtain ⟨S₀, hS₀⟩ := Global.exists_finset_not_liesOver S
  refine ⟨S₀, fun p hp v ℓ hℓ => ?_⟩
  exact cmHarrisCoefficientModel_of_componentModels D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q ρ existence geometry U hRigid v ℓ hℓ
    (fun c => hS c v.1 (hS₀ p hp v c))

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
