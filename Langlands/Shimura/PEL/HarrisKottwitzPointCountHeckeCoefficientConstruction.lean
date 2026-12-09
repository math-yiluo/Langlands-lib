import Langlands.Shimura.PEL.HarrisKottwitzPointCountHeckeCoefficientMap
import Langlands.Shimura.Coefficients.EtaleInverseImageFrameEvaluation
import Langlands.Global.Arithmetic.HenniartCompletionConjugation

/-! # Point-count coefficients for a tame Hecke arrow -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.Global.AdelicFunctoriality
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.Picard
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.Coefficients Langlands.GaloisRepresentation
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite

set_option autoImplicit false
set_option Elab.async false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000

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
variable {Vcoeff : Type} [AddCommGroup Vcoeff] [Module K Vcoeff] [Module.Finite K Vcoeff]
variable (U : SmallTameLevel D p)
variable (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation Vcoeff)
variable (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove K ℓ.1) (g : TameGroup D p)
variable (v : FinitePlacesAbove F (rationalPrimePlace p))

open Langlands.Geometry Langlands.Geometry.EtaleInverseImage
open Langlands.Shimura.PEL.KottwitzPointCount

private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

local notation "Oλ" => CoefficientIntegers lam.1
local notation "Modλ" => ModuleCat.{0} Oλ
local notation "repr" U:arg => cmIntegralRepresentation hRep U
local notation "W" => cmSmallTameHeckeLevel U g
local notation "tower" => cmHarrisPointCountTraitTower hRep v
local notation "Z" => ((tower).obj W).left
local notation "leftLeg" => ((tower).map (cmSmallTameHeckeLeft U g)).left
local notation "rightLeg" => ((tower).map (cmSmallTameHeckeRight U g)).left
local notation "coeff" => cmHarrisPointCountLambdaCoefficients Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam v
local notation "frameGroups" => cmHarrisPointCountHeckeFrameGroups Kp U ρ ℓ lam g
local notation "frameCovers" => cmHarrisPointCountHeckeFrameCovers Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g v
local notation "frameTorsors" => cmHarrisPointCountHeckeFrameCover_isFiniteGeometricTorsor Kp
  hRep hEtale dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v
local notation "leftGroupMap" => cmHarrisPointCountHeckeLeftFrameGroupMap Kp U ρ ℓ lam g
local notation "rightGroupMap" => cmHarrisPointCountHeckeRightFrameGroupMap Kp U ρ ℓ lam g
local notation "leftFrameMaps" => cmHarrisPointCountHeckeLeftFrameMaps Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g v
local notation "rightFrameMaps" => cmHarrisPointCountHeckeRightFrameMaps Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g v
local notation "frames" => etaleAssociatedVaryingSystemFunctor (R := Oλ) Z frameCovers frameTorsors
local notation "restrict" φ:arg => EquivariantDiagram.groupRestriction Modλ φ

section Chart

variable {R : Type} [CommRing R] {X₀ Z₀ T₀ : Scheme.{0}} {G H : Type} [Group G] [Group H]

local notation "Mod" => ModuleCat.{0} R
local notation "Const" => constantSheaf T₀.smallEtaleTopology Mod

private theorem legChartEvaluation (f : Z₀ ⟶ X₀) (d : T₀ ⟶ Z₀) [Etale (d ≫ f)]
    (Y : Action X₀.Etale G) (M : Action Mod G) (S : Action Z₀.Etale H) (φ : H →* G)
    (a : S ⟶ (Action.res Z₀.Etale φ).obj ((etaleTorsorPullbackFunctor f G).obj Y))
    {V : T₀.Etale} (b : V ⟶ (etaleObjectPullback d).obj S.V)
    (t : (EtalePullback.siteMap (d ≫ f)).obj V ⟶ Y.V)
    (ht : b.left ≫ pullback.fst S.V.hom d ≫ a.hom.left ≫ pullback.fst Y.V.hom f = t.left) :
    ((inverseImage d R).map
        ((inverseImageConstantAssociatedMap f R Y).app M ≫
          etaleCrossCoverMap Z₀ φ a (𝟙 ((Action.res Mod φ).obj M)))).hom.app (op V) ≫
      inverseImageAssociatedSectionEvaluation d S ((Action.res Mod φ).obj M) b =
      (((inverseImageComp R f d).app ((etaleAssociatedFunctor X₀ Y).obj M) ≪≫
        (inverseImageIsoRestriction (d ≫ f) R).app
          ((etaleAssociatedFunctor X₀ Y).obj M)).hom).hom.app (op V) ≫
        etaleAssociatedSectionEvaluation Y M ((EtalePullback.siteMap (d ≫ f)).obj V) t ≫
        ((EtalePullback.constantPullbackIso (d ≫ f) Mod).hom.app M.V).hom.app (op V) := by
  let l := b ≫ (etaleObjectPullback d).map a.hom ≫ (etaleObjectPullbackComp f d).inv.app Y.V
  have hl : l ≫ etaleTorsorPullbackCompMap f d Y = b ≫ (etaleObjectPullback d).map a.hom := by
    change (b ≫ _ ≫ (etaleObjectPullbackComp f d).inv.app Y.V) ≫
      (etaleObjectPullbackComp f d).hom.app Y.V = _
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have hp : (EtalePullback.siteMap (d ≫ f)).map l ≫ etalePullbackProjection (d ≫ f) Y.V = t := by
    apply MorphismProperty.Over.Hom.ext
    change l.left ≫ pullback.fst Y.V.hom (d ≫ f) = t.left
    have h := congrArg (fun k : V ⟶
        (etaleObjectPullback d).obj ((etaleObjectPullback f).obj Y.V) =>
        k.left ≫ pullback.fst (pullback.snd Y.V.hom f) d ≫ pullback.fst Y.V.hom f) hl
    change
      (l.left ≫ ((etaleObjectPullbackComp f d).hom.app Y.V).left) ≫
          pullback.fst (pullback.snd Y.V.hom f) d ≫ pullback.fst Y.V.hom f =
        (b.left ≫ ((etaleObjectPullback d).map a.hom).left) ≫
          pullback.fst (pullback.snd Y.V.hom f) d ≫ pullback.fst Y.V.hom f at h
    have hmap := etaleObjectPullback_map_fst d a.hom
    change ((etaleObjectPullback d).map a.hom).left ≫
        pullback.fst (pullback.snd Y.V.hom f) d =
      pullback.fst S.V.hom d ≫ a.hom.left at hmap
    simpa only [Category.assoc, etaleObjectPullbackComp_hom_fst_fst, reassoc_of% hmap, ht] using h
  let c : (Action.res Mod φ).obj M ⟶ (Action.res Mod φ).obj M := 𝟙 _
  rw [inverseImageAssociatedSectionEvaluation_comp f d Y M φ a c b l hl,
    inverseImageAssociatedSectionEvaluation_etale, hp]
  have hid : c.hom = 𝟙 M.V := rfl
  let F := (etaleAssociatedFunctor X₀ Y).obj M
  let E := sheafToPresheaf T₀.smallEtaleTopology Mod ⋙
    (CategoryTheory.evaluation _ _).obj (op V)
  let CE := Const ⋙ E
  have hc : CE.map c.hom = 𝟙 (CE.obj M.V) := calc
    CE.map c.hom = CE.map (𝟙 M.V) :=
      congrArg (fun k : M.V ⟶ M.V => CE.map k) hid
    _ = _ := CE.map_id M.V
  let p := (inverseImageComp R f d).hom.app F
  let q := (inverseImageIsoRestriction (d ≫ f) R).hom.app F
  let u : E.obj ((EtalePullback.restriction (d ≫ f) Mod).obj F) ⟶ _ :=
    etaleAssociatedSectionEvaluation Y M ((EtalePullback.siteMap (d ≫ f)).obj V) t
  let v : _ ⟶ CE.obj M.V :=
    ((EtalePullback.constantPullbackIso (d ≫ f) Mod).hom.app M.V).hom.app (op V)
  change E.map p ≫ (E.map q ≫ u ≫ v) ≫ CE.map c.hom = E.map (p ≫ q) ≫ u ≫ v
  calc
    _ = E.map p ≫ (E.map q ≫ u ≫ v) ≫ 𝟙 (CE.obj M.V) :=
      congrArg (fun k : CE.obj M.V ⟶ CE.obj M.V => E.map p ≫ (E.map q ≫ u ≫ v) ≫ k) hc
    _ = E.map p ≫ E.map q ≫ u ≫ v :=
      congrArg (fun k => E.map p ≫ k) (Category.comp_id (E.map q ≫ u ≫ v))
    _ = (E.map p ≫ E.map q) ≫ u ≫ v := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun k => k ≫ u ≫ v) (E.map_comp p q).symm

end Chart

local notation "legIso" f:arg φ:arg a:arg => cmHarrisPointCountHeckeLegIso Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g v f φ a
local notation "Uλ" r:arg => cmHarrisTameLambdaLevel Kp U ρ ℓ lam (Opposite.unop r + 1)
local notation "N" r:arg => cmHarrisPointCountHeckeFrameLevel Kp U ρ ℓ lam g r
local notation "Nle" r:arg => cmHarrisPointCountHeckeFrameLevel_le Kp U ρ ℓ lam g r
local notation "frame" r:arg => cmHarrisPointCountHeckeFrameCover Kp hRep hEtale
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v r
local notation "frameModel" r:arg => cmHarrisPointCountNormalCoverModelIso hRep v Kp hEtale
  dualityNaturality existence geometry hGen q hRigid (Nle r)
local notation "frameOver" r:arg => cmHarrisPointCountNormalCoverModelIso_over hRep v Kp hEtale
  dualityNaturality existence geometry hGen q hRigid (Nle r)
local notation "incl" r:arg => cmSmallTameInclusion (Nle r)
local notation "refinement" r:arg => ((tower).obj (N r)).left
local notation "refMap" r:arg => ((tower).map (incl r)).left
local notation "leftFine" r:arg => cmSmallTameHeckeLeft (Uλ r) g
local notation "rightFine" r:arg => cmSmallTameHeckeRight (Uλ r) g
local notation "frameLift" r:arg a:arg => cmHarrisPointCountHeckeFrameLift Kp hRep hEtale
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v r a
local notation "λcover" r:arg => (coeff).covers.action r
local notation "λmodule" r:arg => (coeff).modules.action r

include hEtale dualityNaturality existence geometry hGen q hRigid in
private theorem refinementCover (r : ℕᵒᵖ) :
    Etale (refMap r) ∧ IsFinite (refMap r) ∧ Surjective (refMap r) := by
  have h := cmHarrisPointCountTraitTower_finiteEtale hRep v hEtale (incl r)
  refine ⟨h.2, h.1, ?_⟩
  let _ : Surjective (frame r).V.hom := ⟨(frameTorsors r).2.2.1⟩
  have he : (frameModel r).inv ≫ (frame r).V.hom = refMap r := by
    rw [← frameOver r, Iso.inv_hom_id_assoc]
  rw [← he]
  infer_instance

private def frameChart (r : ℕᵒᵖ) (V : (refinement r).Etale) :
    V ⟶ (etaleObjectPullback (refMap r)).obj (frame r).V :=
  MorphismProperty.Over.homMk
    (pullback.lift (V.hom ≫ (frameModel r).inv) V.hom (by
      rw [Category.assoc, ← frameOver r, Iso.inv_hom_id_assoc]))
    (pullback.lift_snd _ _ _)

private theorem frameChart_fst (r : ℕᵒᵖ) (V : (refinement r).Etale) :
    (frameChart Kp hRep hEtale dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v
      r V).left ≫ pullback.fst (frame r).V.hom (refMap r) = V.hom ≫ (frameModel r).inv := by
  apply pullback.lift_fst

/-- The point-count coefficient map on a tame Hecke arrow, evaluated on the
common refinement by the scaled lattice transport at each positive exponent. -/
def cmHarrisPointCountHeckeCoefficients :
    PointCountHeckeCoefficients D v ρ ℓ lam (repr U) coeff g (repr W) := by
  let hs := exists_cmHarrisTameLambdaLattice_pow_smul_mem Kp U ρ ℓ lam g U
  let e := Classical.choose hs
  letI : Fact (harrisCoefficientPrime ℓ.1).Prime := ⟨harrisCoefficientPrime_prime ℓ.1⟩
  have hprime : CompletionPadic.residuePrime ℓ.1 = harrisCoefficientPrime ℓ.1 :=
    residuePrime_eq_of_natCast_mem ℓ.1 (harrisCoefficientPrime_mem ℓ.1)
  let hm (x : (coeff).lattice) :
      CompletionPadic.residuePrime ℓ.1 ^ e • tameLambdaAction D ρ ℓ lam g x.1 ∈ (coeff).lattice := by
    rw [hprime]
    exact Classical.choose_spec hs x.1 x.2
  let m := CompletionPadic.residuePrime ℓ.1 ^ e
  let latticeMap := cmHarrisPointCountHeckeModuleTransport Kp hRep hEtale dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam g v m hm
  let leftIso := legIso leftLeg leftGroupMap leftFrameMaps
  let rightIso := legIso rightLeg rightGroupMap rightFrameMaps
  refine
    { scaleExponent := e
      preservesLattice := hm
      coefficientMap := cmHarrisPointCountHeckeCoefficientMap Kp hRep hEtale dualityNaturality
        existence geometry hGen q hRigid U ρ ℓ lam g v m hm
      leftEtale := (cmHarrisPointCountTraitTower_finiteEtale hRep v hEtale
        (cmSmallTameHeckeLeft U g)).2
      rightEtale := (cmHarrisPointCountTraitTower_finiteEtale hRep v hEtale
        (cmSmallTameHeckeRight U g)).2
      refinements := fun r => (N r).obj
      ref_le := fun r => Nle r
      models := fun r => repr (N r)
      refinementCover := refinementCover Kp hRep hEtale dualityNaturality existence geometry
        hGen q hRigid U ρ ℓ lam g v
      leftLift := fun r => (leftFine r).hom
      rightLift := fun r => (rightFine r).hom
      left_element := fun _ => rfl
      right_element := fun _ => rfl
      left_over := fun r => cmHarrisPointCountHeckeFrameLift_over Kp hRep hEtale dualityNaturality
        existence geometry hGen q hRigid U ρ ℓ lam g v r (leftFine r) (cmSmallTameHeckeLeft U g)
        (cmHarrisPointCountHeckeLeftFrameSquare Kp U ρ ℓ lam g r)
      right_over := fun r => cmHarrisPointCountHeckeFrameLift_over Kp hRep hEtale dualityNaturality
        existence geometry hGen q hRigid U ρ ℓ lam g v r (rightFine r) (cmSmallTameHeckeRight U g)
        (cmHarrisPointCountHeckeRightFrameSquare Kp U ρ ℓ lam g r)
      transport_evaluation := ?_ }
  intro r V d evaluateLeft evaluateRight
  let _ : Etale d := (refinementCover Kp hRep hEtale dualityNaturality existence geometry
    hGen q hRigid U ρ ℓ lam g v r).1
  let _ : Etale leftLeg := (cmHarrisPointCountTraitTower_finiteEtale hRep v hEtale
    (cmSmallTameHeckeLeft U g)).2
  let _ : Etale rightLeg := (cmHarrisPointCountTraitTower_finiteEtale hRep v hEtale
    (cmSmallTameHeckeRight U g)).2
  let b := frameChart Kp hRep hEtale dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v
    r V
  let leftEval := inverseImageAssociatedSectionEvaluation d (frame r)
    (((restrict leftGroupMap).obj (coeff).modules).action r) b
  let rightEval := inverseImageAssociatedSectionEvaluation d (frame r)
    (((restrict rightGroupMap).obj (coeff).modules).action r) b
  have hb : b.left ≫ pullback.fst (frame r).V.hom d = V.hom ≫ (frameModel r).inv :=
    frameChart_fst Kp hRep hEtale dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v
      r V
  have hleft : ((inverseImage d Oλ).map (leftIso.hom.app r)).hom.app (op V) ≫ leftEval =
      evaluateLeft := by
    apply legChartEvaluation leftLeg d (λcover r) (λmodule r) (frame r)
      ((leftGroupMap).app r).hom ((EquivariantDiagram.evaluation r).map leftFrameMaps) b
    change b.left ≫ pullback.fst (frame r).V.hom d ≫
      ((leftFrameMaps).hom.app r).left ≫ pullback.fst (λcover r).V.hom leftLeg =
      V.hom ≫ frameLift r (leftFine r)
    have hp : ((leftFrameMaps).hom.app r).left ≫ pullback.fst (λcover r).V.hom leftLeg =
        (frameModel r).hom ≫ frameLift r (leftFine r) := by
      apply pullback.lift_fst
    rw [hp, reassoc_of% hb]
    simp only [Iso.inv_hom_id_assoc]
  have hright : ((inverseImage d Oλ).map (rightIso.hom.app r)).hom.app (op V) ≫ rightEval =
      evaluateRight := by
    apply legChartEvaluation rightLeg d (λcover r) (λmodule r) (frame r)
      ((rightGroupMap).app r).hom ((EquivariantDiagram.evaluation r).map rightFrameMaps) b
    change b.left ≫ pullback.fst (frame r).V.hom d ≫
      ((rightFrameMaps).hom.app r).left ≫ pullback.fst (λcover r).V.hom rightLeg =
      V.hom ≫ frameLift r (rightFine r)
    have hp : ((rightFrameMaps).hom.app r).left ≫ pullback.fst (λcover r).V.hom rightLeg =
        (frameModel r).hom ≫ frameLift r (rightFine r) := by
      apply pullback.lift_fst
    rw [hp, reassoc_of% hb]
    simp only [Iso.inv_hom_id_assoc]
  have hmiddle := inverseImageAssociatedSectionEvaluation_natural d (frame r)
    (((restrict rightGroupMap).obj (coeff).modules).action r)
    ((EquivariantDiagram.evaluation r).map latticeMap) b
  let E := inverseImage d Oλ ⋙ sheafToPresheaf (refinement r).smallEtaleTopology Modλ ⋙
    (CategoryTheory.evaluation _ _).obj (op V)
  change E.map (((frames).map latticeMap).app r) ≫ leftEval =
    rightEval ≫ _ at hmiddle
  change E.map (rightIso.hom.app r ≫ ((frames).map latticeMap).app r ≫
      leftIso.inv.app r) ≫ evaluateLeft =
    evaluateRight ≫ ((constantSheaf (refinement r).smallEtaleTopology Modλ).map
      (latticeMap.hom.app r)).hom.app (op V)
  change E.map (leftIso.hom.app r) ≫ leftEval = evaluateLeft at hleft
  change E.map (rightIso.hom.app r) ≫ rightEval = evaluateRight at hright
  rw [← hleft, ← hright]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← E.map_comp_assoc (leftIso.inv.app r) (leftIso.hom.app r), Iso.inv_hom_id_app,
    E.map_id, Category.id_comp, hmiddle]
  rfl

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

