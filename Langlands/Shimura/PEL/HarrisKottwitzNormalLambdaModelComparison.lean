import Langlands.Shimura.Coefficients.EtaleScalarProjectionRestriction
import Langlands.Shimura.PEL.HarrisKottwitzNormalLambdaGenericComparison
import Langlands.Shimura.PEL.HarrisKottwitzPointCountHeckeConjugateRestriction

/-! # The single-place comparison of the normal coefficients on the trait -/
noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.Coefficients
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option Elab.async false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option maxRecDepth 1500

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
variable {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
variable [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
variable {C : HarrisSignatureCharts D.toSecondKindInvolution n
  (harrisCMSection E (algebraMap L F) τ₀)}
variable {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
variable (Kp : PrimeLocalHyperspecialLevel D C p Dat)

variable {P : Prerequisites.{0}} {h : Global.RationalProfiniteIntegerAdeleComparison}
variable {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
variable {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
variable (hRep : IntegralRepresentabilityStatement Dat P hAway compatibility)
variable (hEtale : IntegralLevelMapFiniteEtaleStatement Dat P hAway compatibility)
variable (v : FinitePlacesAbove F (rationalPrimePlace p))
variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
variable (existence : RelativeDualSchemeExistenceStatement.{0})
variable (geometry : RelativeDualSchemeGeometryStatement.{0})
variable (hGen : GenericFibreComparisonStatement D C P dualityNaturality compatibility hAway Dat Kp)
variable (q : CMRepresentabilityStatement D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale)
variable (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h torsionFiniteEtale U.obj)

variable [Module.Finite ℚ A] {K : Type} [Field K] [NumberField K]
variable {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
variable (U : SmallTameLevel D p)
variable (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
variable (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove K ℓ.1)

open Langlands.Cohomology
open Langlands.Geometry.EtaleCohomologyAction EtaleDerivedSections
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz EtaleProductRingProjection

variable (g : TameGroup D p) (r : ℕᵒᵖ)
variable (hProper : IntegralDivisionProperStatement Dat P hAway compatibility)
variable (hdiv : D.IsDivision) (hℓ : ℓ.1 ≠ rationalPrimePlace p)

local notation "w" => placeConj (E := E) (rationalPrimePlace p) v
private local instance : (w).1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := (w).2
private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

local notation "wide" U:arg => Kp.smallProductLevelFunctor.obj U
local notation "V" => cmSmallTameHeckeRefinement U g

local notation "normalLeft" => cmSmallTameInclusion (cmSmallTameHeckeRefinement_le_base U g)
local notation "incl" => cmSmallTameInclusion (cmSmallTameHeckeRefinement_le U g)
local notation "forget" => cmSmallTameHeckeLeft U g
local notation "translate" => cmSmallTameHeckeRight U g
local notation "normalRight" => incl ≫ translate
local notation "hVU" => smallProductLevel_le Kp (cmSmallTameHeckeRefinement_le_base U g)
local notation "inclusion" => smallCMInclusion D hVU
local notation "schemes" => cmSchemeTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q
local notation "rationalModels" => representedCMOverTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  (chosenCMLevelRepresentation D C P.preservation P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability P.square P.universality dualityNaturality
    P.polarizationBaseChange compatibility h torsionFiniteEtale q)
local notation "genericAt" B:arg => ((Kp.smallProductLevelFunctor ⋙ rationalModels).obj B).left
local notation "models" => cmIntegralTraitTower hRep (w).1
local notation "M" B:arg => cmIntegralTraitCoefficientModel ρ hRep hEtale (w) Kp
  dualityNaturality existence geometry hGen q hRigid ℓ B hProper hdiv hℓ
local notation "forgetModel" => ((models).map (normalLeft)).left
local notation "translateModel" => ((models).map (normalRight)).left
local notation "j" B:arg => cmIntegralTraitGenericInclusion hRep (w).1 Kp
  dualityNaturality existence geometry hGen q B
local notation "X" => ((models).obj U).left
local notation "Y" => ((models).obj V).left
local notation "Oλ" => CoefficientIntegers lam.1
local notation "Rcoeff" => HarrisCoefficientIntegers K ℓ.1
local notation "factors" => fun l : FinitePlacesAbove K ℓ.1 => CoefficientIntegers l.1
local notation "ev" => Pi.evalRingHom factors lam
local notation "E[" Z "]" => sheafExtendScalars ev Z
local notation "J[" f "]" => inverseImage f Oλ
local notation "I[" f "]" => inverseImage f Rcoeff
local notation "P[" f "]" => inverseImageScalarProjection ev f
local notation "k" => op (r.unop + 1)
local notation "m" => harrisCoefficientPrime ℓ.1
local notation "hecke" => cmHarrisPointCountHeckeCoefficients Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g v
local notation "a" => (CompletionPadic.residuePrime ℓ.1 ^ (hecke).scaleExponent)

variable (e : ℕ) (he : CMHarrisLatticeScaled D ρ ℓ.1 (inclusion) e)
variable {s t : ℕ}
variable (f : (⟨Kp.smallProductLevelFunctor.obj V, s⟩ : CMScaledLevel D ρ ℓ.1) ⟶
  ⟨Kp.smallProductLevelFunctor.obj U, t⟩)
variable (hf : f.hom = Kp.smallProductLevelFunctor.map (normalRight))

local notation "forgetGen" => (schemes).map (inclusion)
local notation "translateGen" => (schemes).map f.hom
local notation "β" => (m ^ e * m ^ (t - s))

private theorem normalForgetSquare : j V ≫ forgetModel = forgetGen ≫ j U := by
  have hs := cmIntegralTraitGenericInclusion_naturality hRep (w).1 Kp dualityNaturality
    existence geometry hGen q (normalLeft)
  change j V ≫ forgetModel = (schemes).map (Kp.smallProductLevelFunctor.map (normalLeft)) ≫ j U at hs
  rwa [cmSmallTameInclusion_product] at hs

include hf in
private theorem normalTranslateSquare : j V ≫ translateModel = translateGen ≫ j U := by
  rw [hf]
  exact cmIntegralTraitGenericInclusion_naturality hRep (w).1 Kp dualityNaturality
    existence geometry hGen q (normalRight)

local notation "ha" => normalForgetSquare Kp hRep v dualityNaturality existence geometry hGen q U g
local notation "hb" => normalTranslateSquare Kp hRep v dualityNaturality existence geometry hGen q U ρ ℓ g f hf
local notation "normalModel" =>
  cmHarrisNormalLefschetzModelCoefficient D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality dualityNaturality
    P.polarizationBaseChange compatibility h torsionFiniteEtale q (w).1 ρ ℓ.1 existence geometry
    hRigid (wide U) (wide V) hVU e he (M U) (M V) forgetModel (ha) f translateModel (hb)
local notation "normalGen" => cmHarrisNormalLefschetzGenericCoefficient D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  q ρ ℓ.1 existence geometry hRigid (wide U) (wide V) hVU e he f k
local notation "pointGen" => cmHarrisPointCountHeckeNormalGenericCoefficient Kp hRep
  hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g r f hf
local notation "λSystem" => cmIntegralTraitTameLambdaSystem Kp hRep hEtale (w)
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam
local notation "pointModel" => cmHarrisPointCountHeckeConjugateRefinementCoefficient Kp hRep
  hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g
local notation "η" hπ:max => cmIntegralTraitTameLambdaSystemIso Kp hRep hEtale (w)
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam hProper hdiv hℓ hπ
local notation "cokProj" π:max => cmHarrisUniformizerProjection lam π (M U).coefficients r
local notation "reduce" π:max => cmHarrisUniformizerCorrespondenceCoefficient lam π
  forgetModel translateModel (normalModel)
local notation "cmp" => (M U).genericComparison.app k

/-- The normal Lefschetz coefficient on the integral single-place associated system. -/
def cmHarrisNormalLefschetzLambdaModelCoefficient {π : Oλ} (hπ : Irreducible π) :
    λSystem ⋙ J[translateModel] ⟶ λSystem ⋙ J[forgetModel] :=
  transportCorrespondenceCoefficient (η hπ) (reduce π)

private theorem inverseImageSquare_symm {R : Type} [CommRing R] {X₀ Y₀ X₁ Y₁ : Scheme.{0}}
    (a₀ : Y₀ ⟶ X₀) (i : X₁ ⟶ X₀) (j₀ : Y₁ ⟶ Y₀) (a₁ : Y₁ ⟶ X₁)
    (h : j₀ ≫ a₀ = a₁ ≫ i) :
    (inverseImageSquare R a₀ i j₀ a₁ h).symm = inverseImageSquare R i a₀ a₁ j₀ h.symm := by
  have congrSymm {Z T : Scheme.{0}} {u v : Z ⟶ T} (eq : u = v) :
      (inverseImageCongr R eq).inv = (inverseImageCongr R eq.symm).hom := by
    cases eq
    rw [inverseImageCongr_refl]
    rfl
  apply Iso.ext
  simp only [inverseImageSquare, projectionInverseImageIso, Iso.trans_inv, Iso.trans_hom,
    Iso.symm_hom, Iso.symm_inv, Category.assoc, congrSymm]

local notation "S[" h "]" => (inverseImageSquare Oλ _ (j U) (j V) _ h).app (λSystem.obj r)
local notation "R[" h "]" => scalarProjectionLegIso (j U) (j V) (cmp) _ _ h

private theorem restrictPointModel :
    J[j V].map ((pointModel).app r) ≫ S[ha].hom = S[hb].hom ≫ (pointGen) := by
  have h₁ : (schemes).map (Kp.smallProductLevelFunctor.map (incl ≫ forget)) = forgetGen := by
    rw [cmSmallTameHeckeRefinement_left, cmSmallTameInclusion_product]
  have h₂ : (schemes).map (Kp.smallProductLevelFunctor.map (normalRight)) = translateGen :=
    congrArg (schemes).map hf.symm
  have hc := cmHarrisPointCountHeckeConjugateGenericCoefficientAtLegs_eq_restriction Kp hRep
    hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g r h₁ h₂ (ha).symm (hb).symm
  change (pointGen) = _ at hc
  rw [hc]
  simp only [correspondenceCoefficient, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, ← inverseImageSquare_symm _ _ _ _ (ha),
    ← inverseImageSquare_symm _ _ _ _ (hb), Iso.symm_hom, Iso.symm_inv,
    Iso.app_hom, Iso.hom_inv_id_app_assoc]

private theorem restrictNormalModel :
    I[j V].map ((normalModel).app k) = R[hb].hom ≫ (normalGen) ≫ R[ha].inv := by
  change I[(M V).genericInclusion].map ((normalModel).app k) = _
  rw [cmHarrisNormalLefschetzModelCoefficient_generic]
  simp only [scalarProjectionLegIso, cmHarrisTransporterGenericSourceIso, inverseImageSquare,
    projectionInverseImageIso, Iso.app_hom, Iso.app_inv, Iso.trans_hom, Iso.trans_inv,
    inverseImageCongr_refl, Iso.refl_hom, Iso.refl_inv, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.mapIso_hom, Functor.mapIso_inv,
    Functor.associator_hom_app, Functor.associator_inv_app, NatTrans.comp_app,
    Iso.symm_inv, Iso.symm_hom, Category.assoc, Category.id_comp, Category.comp_id]
  rfl

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 3200 in
private theorem integralScalarProjection {π : Oλ} (hπ : Irreducible π) :
    a • (E[Y].map ((normalModel).app k) ≫ P[forgetModel] (cokProj π ≫ (η hπ).hom.app r)) =
      β • (P[translateModel] (cokProj π ≫ (η hπ).hom.app r) ≫ (pointModel).app r) := by
  have hLocal : IsFiniteLocallyConstantEtaleSheaf (λSystem.obj r) := by
    let T := (cmIntegralTraitLambdaCovers Kp hRep hEtale (w).1 dualityNaturality
      existence geometry hGen q hRigid U ρ ℓ lam).action k
    let latticeAction := cmHarrisTameLambdaLatticeAction Kp U ρ ℓ lam
    let ideal := IsLocalRing.maximalIdeal Oλ
    let stageModule := (congruenceCoefficientDiagram ideal latticeAction).action k
    let : Module.Finite Oλ latticeAction.V := inferInstanceAs
      (Module.Finite Oλ (cmHarrisTameLambdaLattice Kp U ρ ℓ lam).carrier)
    let : Finite (Oλ ⧸ ideal ^ (r.unop + 1)) := inferInstanceAs
      (Finite (Oλ ⧸ IsLocalRing.maximalIdeal Oλ ^ (r.unop + 1)))
    let : Finite stageModule.V := torsionAction_finite ideal latticeAction (r.unop + 1)
    have hT := cmIntegralTraitLambdaCovers_isFiniteGeometricTorsor Kp hRep hEtale (w).1
      dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam k
    exact etaleAssociated_isFiniteLocallyConstant T hT stageModule
  let : Smooth (M V).model.hom := (M V).smooth
  refine scalarProjection_intertwine_of_inverseImage ev (j U) (j V) (cmp) _ (ha) (hb)
    ((normalModel).app k) ((pointModel).app r) (normalGen) (pointGen)
    (inverseImage_map_bijective_of_smoothTrait _ _ _ (M V).genericPullback
      (hLocal.inverseImage forgetModel)).injective
    (restrictNormalModel Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid
      U ρ ℓ g r hProper hdiv hℓ e he f hf)
    (restrictPointModel Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid
      U ρ ℓ lam g r f hf) a β ?_
  let genericProjection := E[genericAt U].map (cmp).inv ≫
    P[j U] (cokProj π ≫ (η hπ).hom.app r)
  change a • (E[genericAt V].map (normalGen) ≫ P[forgetGen] genericProjection) =
    β • (P[translateGen] genericProjection ≫ (pointGen))
  let comparison := cmIntegralTraitTameLambdaGenericProjection Kp hRep hEtale (w)
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam hProper hdiv hℓ hπ r
  have hp : genericProjection = comparison := rfl
  have hs := cmHarrisNormalLefschetzGenericCoefficient_projection Kp hRep hEtale v dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam g r hProper hdiv hℓ e he f hf hπ
  change a • (E[genericAt V].map (normalGen) ≫ P[forgetGen] comparison) =
    β • (P[translateGen] comparison ≫ (pointGen)) at hs
  rwa [hp]

set_option maxHeartbeats 4400000 in
/-- The integral normal and point-count coefficients agree on positive uniformizer stages
after identifying the single-place systems and multiplying by their respective weights. -/
theorem cmHarrisNormalLefschetzLambdaModelCoefficient_eq {π : Oλ} (hπ : Irreducible π) :
    a • ((cmHarrisNormalLefschetzLambdaModelCoefficient Kp hRep hEtale v dualityNaturality
      existence geometry hGen q hRigid U ρ ℓ lam g hProper hdiv hℓ e he f hf hπ).app r) =
      β • (pointModel).app r := by
  let Q := cokProj π
  let ηr := (η hπ).app r
  have hQ : Epi Q := cmHarrisUniformizerProjection_epi lam π (M U).coefficients r
  have hη : Epi ηr.hom := inferInstance
  let : Epi (Q ≫ ηr.hom) := epi_comp' hQ hη
  have : Epi (J[translateModel].map (Q ≫ ηr.hom)) := (J[translateModel]).map_epi (Q ≫ ηr.hom)
  apply (cancel_epi (J[translateModel].map (Q ≫ ηr.hom))).1
  have ht := congrArg (fun c => c.app r)
    (transportCorrespondenceCoefficient_comp (η hπ) (reduce π))
  change J[translateModel].map ηr.hom ≫ _ = (reduce π).app r ≫ J[forgetModel].map ηr.hom at ht
  unfold cmHarrisNormalLefschetzLambdaModelCoefficient
  simp only [Preadditive.comp_nsmul, Functor.map_comp, Category.assoc]
  rw [ht, ← Category.assoc, projection_cmHarrisUniformizerCorrespondenceCoefficient,
    projectedCorrespondenceCoefficient_app]
  have hs := integralScalarProjection Kp hRep hEtale v dualityNaturality existence
    geometry hGen q hRigid U ρ ℓ lam g r hProper hdiv hℓ e he f hf hπ
  have hs' := congrArg (fun z =>
    (inverseImageExtendScalarsIso ev translateModel).hom.app ((M U).coefficients.obj k) ≫ z) hs
  simpa only [inverseImageScalarProjection, Preadditive.comp_nsmul, Functor.map_comp,
    Category.assoc, Iso.hom_inv_id_app_assoc, Q, ηr, Iso.app_hom] using hs'

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
