import Langlands.Shimura.PEL.HarrisKottwitzNormalGenericFrame
import Langlands.Shimura.PEL.HarrisKottwitzTameCoefficientGenericCovers

/-! # The single-place projection of a generic normal transport frame -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleCohomologyAction
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.Coefficients
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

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

private local instance : v.1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := v.2
private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

local notation "wide" V:arg => Kp.smallProductLevelFunctor.obj V
local notation "models" => cmIntegralTraitTower hRep v.1
local notation "schemes" => cmSchemeTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q
local notation "genericInclusion" V:arg => cmIntegralTraitGenericInclusion hRep v.1 Kp
  dualityNaturality existence geometry hGen q V
local notation "j" => genericInclusion U
local notation "m" => harrisCoefficientPrime ℓ.1
local notation "hm" => harrisCoefficientPrime_ne_zero ℓ.1
local notation "genericLevel" k:arg => cmHarrisCoefficientLevel D ρ ℓ.1 (wide U) m hm k
local notation "fullLevel" k:arg => cmHarrisTameCoefficientLevel Kp ρ ℓ U m hm k
local notation "lambdaLevel" k:arg => cmHarrisTameLambdaLevel Kp U ρ ℓ lam k
local notation "levelComparison" k:arg => cmHarrisTameCoefficientLevel_product Kp ρ ℓ U m hm k
local notation "lambdaForget" k:arg => cmSmallTameInclusion
  (cmHarrisTameCoefficientLevel_le_lambda Kp U ρ ℓ lam k)
local notation "fullCovers" => cmIntegralTraitFullCoefficientCovers Kp hRep hEtale v.1
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ
local notation "lambdaCovers" => cmIntegralTraitLambdaCovers Kp hRep hEtale v.1
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam
local notation "genericComparison" k:arg =>
  (cmIntegralTraitFullGenericCoverComparison Kp hRep hEtale v dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ).hom.app (op k)
local notation "coverProjection" k:arg =>
  (cmIntegralTraitFullCoefficientCoverProjection Kp hRep hEtale v.1 dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam).hom.app (op k)
local notation "cover" => cmHarrisNormalLefschetzFrameCover D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  q existence geometry hRigid

variable {V T : SmallCMLevel D} {s t : ℕ}
variable (f : (⟨V, s⟩ : CMScaledLevel D ρ ℓ.1) ⟶ ⟨Kp.smallProductLevelFunctor.obj U, t⟩)
variable (k : ℕ) (hT : T.obj.subgroup ≤ (cmScaledTransportLevel D ℓ.1 ρ f k k).obj.subgroup)
variable {Q : ((schemes).obj V).Etale} (b : Q ⟶ cover (hT.trans (cmScaledTransportLevel_le D ℓ.1 ρ f k k)))

local notation "leg" => (schemes).map f.hom
local notation "datum" => cmHarrisTransportDatum D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q existence geometry
  hRigid ℓ.1 ρ f (le_refl k) leg rfl
local notation "lift" => cmHarrisTransportFrameLift D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q ρ ℓ.1
  existence geometry hRigid f k hT b
local notation "lambdaCover" => (lambdaCovers).obj.obj (op k)
local notation "fullCover" => (fullCovers).obj.obj (op k)
local notation "genericCover" =>
  (cmNormalGeometricTorsor_of_dominantCriterion D C P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
    dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale (wide U)
    (genericLevel k) (cmHarrisCoefficientLevel_le D ρ ℓ.1 (wide U) m hm k) q existence geometry
    (hRigid (wide U)) DominantUnramifiedEtaleProof.dominantUnramifiedEtale.{0}).val.V
local notation "refinedArrow" =>
  smallCMTransporterRestrict D f.hom T (genericLevel k)
    (fun x hx => cmScaledTransportLevel_conj D ℓ.1 ρ f k k x (hT hx))

/-- Project the source lift of a normal transport frame to the single-place cover on the trait. -/
def cmHarrisTransportFrameLambdaLift :
    Q ⟶ (etaleObjectPullback leg).obj ((etaleObjectPullback j).obj lambdaCover) :=
  (lift) ≫ (datum).toSource ≫ (etaleObjectPullback leg).map (genericComparison k) ≫
    (etaleObjectPullback leg).map ((etaleObjectPullback j).map (coverProjection k))

/-- A tame fine-level arrow with the translating element of the leg induces
the first coordinate of the projected source lift. -/
@[reassoc]
theorem cmHarrisTransportFrameLambdaLift_fst {N : SmallTameLevel D p}
    (hTN : T.obj.subgroup ≤ (wide N).obj.subgroup)
    (a : N ⟶ lambdaLevel k)
    (ha : (Kp.smallProductLevelFunctor.map a).hom.element = f.hom.hom.element) :
    (cmHarrisTransportFrameLambdaLift Kp hRep hEtale v dualityNaturality existence geometry hGen
        q hRigid U ρ ℓ lam f k hT b).left ≫
      pullback.fst ((etaleObjectPullback j).obj lambdaCover).hom leg ≫
      pullback.fst (lambdaCover).hom j =
    b.left ≫ (schemes).map (smallCMInclusion D hTN) ≫ genericInclusion N ≫ ((models).map a).left := by
  let projectCover := (etaleObjectPullback j).map (coverProjection k)
  let compareCover := genericComparison k
  have project_fst :
      ((etaleObjectPullback leg).map projectCover).left ≫
          pullback.fst ((etaleObjectPullback j).obj lambdaCover).hom leg =
        pullback.fst ((etaleObjectPullback j).obj fullCover).hom leg ≫ projectCover.left :=
    etaleObjectPullback_map_fst leg projectCover
  have compare_fst :
      ((etaleObjectPullback leg).map compareCover).left ≫
          pullback.fst ((etaleObjectPullback j).obj fullCover).hom leg =
        pullback.fst (genericCover).hom leg ≫ compareCover.left :=
    etaleObjectPullback_map_fst leg compareCover
  have forget_fst :
      projectCover.left ≫ pullback.fst (lambdaCover).hom j =
        pullback.fst (fullCover).hom j ≫ (coverProjection k).left :=
    etaleObjectPullback_map_fst j (coverProjection k)
  change (((lift) ≫ (datum).toSource).left ≫
      ((etaleObjectPullback leg).map compareCover).left ≫
      ((etaleObjectPullback leg).map projectCover).left) ≫
      pullback.fst ((etaleObjectPullback j).obj lambdaCover).hom leg ≫
      pullback.fst (lambdaCover).hom j = _
  simp only [Category.assoc, reassoc_of% project_fst, reassoc_of% compare_fst, forget_fst]
  rw [cmHarrisTransportFrameLift_toSource_fst_assoc D C P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
    dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q ρ ℓ.1
    existence geometry hRigid f k hT b]
  have hcompare : compareCover.left ≫ pullback.fst (fullCover).hom j =
      (schemes).map (eqToHom (levelComparison k).symm) ≫ genericInclusion (fullLevel k) :=
    cmIntegralTraitFullGenericCoverComparison_fst Kp hRep hEtale v dualityNaturality
      existence geometry hGen q hRigid U ρ ℓ (op k)
  rw [reassoc_of% hcompare]
  change (b.left ≫ (schemes).map (refinedArrow) ≫ (schemes).map
      (eqToHom (levelComparison k).symm) ≫ genericInclusion (fullLevel k) ≫
      ((models).map (lambdaForget k)).left) = _
  have naturality {I J : SmallTameLevel D p} (d : I ⟶ J) :
      genericInclusion I ≫ ((models).map d).left =
        (schemes).map (Kp.smallProductLevelFunctor.map d) ≫ genericInclusion J :=
    cmIntegralTraitGenericInclusion_naturality hRep v.1 Kp dualityNaturality
      existence geometry hGen q d
  rw [naturality, naturality]
  simp only [← Functor.map_comp_assoc]
  congr 2
  apply congrArg (fun d : T ⟶ wide (lambdaLevel k) => (schemes).map d)
  apply ObjectProperty.hom_ext
  apply CompactOpenLevel.Arrow.ext
  have hid {I J : SmallCMLevel D} (hIJ : I = J) : (eqToHom hIJ).hom.element = 1 := by
    subst J
    rfl
  change f.hom.hom.element * ((eqToHom (levelComparison k).symm).hom.element *
      (Kp.smallProductLevelFunctor.map (lambdaForget k)).hom.element) =
    1 * (Kp.smallProductLevelFunctor.map a).hom.element
  rw [hid, ha]
  change f.hom.hom.element * (1 *
      (Kp.productLevelFunctor.map (lambdaForget k).hom).element) = 1 * f.hom.hom.element
  rw [PrimeLocalHyperspecialLevel.productLevelFunctor_map_element]
  change f.hom.hom.element * (1 *
      (cmPrimeToSplit D p (Fact.out : p.Prime).ne_zero).symm 1) = 1 * f.hom.hom.element
  simp only [map_one, mul_one, one_mul]

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
