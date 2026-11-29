import Langlands.Shimura.PEL.HarrisTaylorCMCompactGluedLevel
import Langlands.Shimura.PEL.HarrisTaylorCMCompactLie

/-! # The amalgamated Harris CM class and its original chart restrictions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open GroupScheme.Tate (Index)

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
  (P : Prerequisites.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

local notation "Bases" => AdmissibleCMBaseCategory D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
local notation "tower" => unpointedClassTower D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality compatibility h htor
local notation "DescentFamily" => CompactTateCMDescentFamily D C P compatibility h htor

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})

local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀
local notation "CMData[" V "," a "," U "]" => HarrisLevelData D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h (HarrisGeometricPoint.hom a) (HarrisGeometricPoint.finiteFibers a) htor
  (V).property.torsionUnits U
local notation "Good[" V "]" => PositiveObjectCondition D C hΦ P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  (D.harrisTaylorReflexStructure C (V).obj.hom)
local notation "Numerical[" V "]" => HarrisNumericalWeilLevel.NumericalObjectCondition D C
  P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  P.square P.universality L (V).obj.hom
local notation "classOf[" V "," a "]" => HarrisNumericalWeilLevel.classOf D C hΦ P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  (D.harrisTaylorReflexStructure C (V).obj.hom) compatibility h
  (HarrisGeometricPoint.hom a) (HarrisGeometricPoint.finiteFibers a) htor
  (V).property.torsionUnits (V).property.pairAdditivity L (V).obj.hom
local notation "eval[" V "," a "]" => geometricFamilyEvaluationEquiv D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  (V).obj.hom compatibility h htor (V).property.torsionUnits (V).property.pairAdditivity a
local notation "moveRep[" V "]" => HarrisTaylorLieWeilLevel.pointMapRepresentative D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality compatibility h htor (V).property.torsionUnits
local notation "fib" a:max => fiberFunctor (HarrisGeometricPoint.hom a) (HarrisGeometricPoint.finiteFibers a)
local notation "connectedClasses" => unpointedClassTowerPresheaf D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality polarizationStability compatibility h htor
local notation "pull" => unpointedClassTowerPullback D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality polarizationStability compatibility h htor
local notation "duals" => unpointedPullbackDualData D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality
local notation "pointPull[" V "," T "," g "," a "]" => geometricFamilyPointPullback D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality dualityNaturality polarizationStability compatibility h htor
  (g).hom.left (V).obj.hom (T).obj.hom (Over.w (g).hom) (V).property.lieNaturality
  (V).property.torsionUnits (T).property.torsionUnits (duals g)
  (V).property.pairAdditivity (T).property.pairAdditivity a
local notation "pullData[" V "," T "," g "," a "," U "]" => levelDataBaseChange D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality dualityNaturality polarizationStability (g).hom.left compatibility h
  (HarrisGeometricPoint.hom a) (HarrisGeometricPoint.finiteFibers a)
  (HarrisGeometricPoint.finiteFibers ((a).comp (g).hom.left)) htor
  (V).property.torsionUnits (T).property.torsionUnits (duals g) U
local notation "rigidity" U:max => CMGeometricCoarseRigidity D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h htor U

set_option maxHeartbeats 2400000 in
private theorem extension_evaluate_classOf {S : Bases} {U : HarrisLevel D}
    {s t : HarrisGeometricPoint S.obj.left} (p : fib s ≅ fib t)
    (x : CMData[S, s, U]) (hx : Good[S] x.1) (hn : Numerical[S] x.1) :
    ((eval[S, s] U).symm (classOf[S, s] x hx hn)).val t =
      classOf[S, t] (moveRep[S] p U x) hx hn := by
  change (classGeometricPointTowerIso D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality
    S.obj.hom compatibility h htor S.property.torsionUnits S.property.pairAdditivity
    s.hom t.hom s.finiteFibers t.finiteFibers).hom.app U (classOf[S, s] x hx hn) = _
  rw [classGeometricPointTowerIso_eq_path D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality
    S.obj.hom compatibility h htor S.property.torsionUnits S.property.pairAdditivity p]
  rfl

namespace CompactTateCMDescentFamily

local notation "PolarizedDescent" => PolarizedCoverDescent D C P compatibility h htor
local notation "actionAt" => PolarizedCoverDescent.actionAtChart D C P compatibility h htor
local notation "actionIso" => PolarizedCoverDescent.actionIsoAtChart D C P compatibility h htor
local notation "datum" => coverDatum D C P compatibility h htor dualityNaturality polarizationStability
local notation "globalLevel" => PolarizedCoverDescent.gluedLevel D C P compatibility h htor
  dualityNaturality polarizationStability
local notation "chartLevel" => PolarizedCoverDescent.chartLevelIso D C P compatibility h htor
  dualityNaturality polarizationStability
local notation "orbitBC" => PolarizedCoverDescent.chartRawOrbitEquiv D C P compatibility h htor
  dualityNaturality polarizationStability
local notation "moveLocal" => CompactTateCMRepresentative.pointMap D C P compatibility h htor
local notation "classified" => CompactTateCMRepresentative.pointedClass D C P compatibility h htor

set_option maxHeartbeats 4800000 in
/-- The normalized global polarized action and invariant level form a
representative satisfying both original object tests. -/
def PolarizedCoverDescent.gluedRepresentative
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U)
    (het : ∀ i, Etale (g i).hom.left)
    (hcov : ∀ x : S.obj.left, ∃ (i : K) (y : (W i).obj.left), (g i).hom.left y = x)
    (R : PolarizedDescent M g (datum M g hv G0 hRigid het)) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (s : HarrisGeometricPoint S.obj.left) :
    {x : CMData[S, s, U] // Good[S] x.1 ∧ Numerical[S] x.1} := by
  let i₀ := (hcov (Classical.arbitrary S.obj.left)).choose
  let X := PolarizedCoverDescent.normalizedAction D C P compatibility h htor
    R ρ hρ het hcov dualityNaturality G0
  exact ⟨⟨X.val, globalLevel g hv G0 hRigid het hcov R ρ hρ i₀ s⟩, X.property⟩

local notation "globalRep" => PolarizedCoverDescent.gluedRepresentative D C P compatibility h htor
  dualityNaturality polarizationStability

set_option maxHeartbeats 4800000 in
/-- The original normalized unpointed class supplied by the glued representative. -/
def PolarizedCoverDescent.gluedClass
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U)
    (het : ∀ i, Etale (g i).hom.left)
    (hcov : ∀ x : S.obj.left, ∃ (i : K) (y : (W i).obj.left), (g i).hom.left y = x)
    (R : PolarizedDescent M g (datum M g hv G0 hRigid het)) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (s : HarrisGeometricPoint S.obj.left) : (tower S).obj U :=
  let x := globalRep g hv G0 hRigid het hcov R ρ hρ s
  (eval[S, s] U).symm (classOf[S, s] x.val x.property.1 x.property.2)

local notation "globalClass" => PolarizedCoverDescent.gluedClass D C P compatibility h htor
  dualityNaturality polarizationStability

set_option maxHeartbeats 7200000 in
/-- The pulled-back invariant level is identified with the original chart
level by the inverse chart isogeny. -/
theorem PolarizedCoverDescent.gluedRepresentative_levelAtChart
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U)
    (het : ∀ i, Etale (g i).hom.left)
    (hcov : ∀ x : S.obj.left, ∃ (i : K) (y : (W i).obj.left), (g i).hom.left y = x)
    (R : PolarizedDescent M g (datum M g hv G0 hRigid het)) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (s : HarrisGeometricPoint S.obj.left)
    (i : K) (a : HarrisGeometricPoint (W i).obj.left)
    (p : fib s ≅ fib (a.comp (g i).hom.left)) (q : fib (M.point i) ≅ fib a) :
    let i₀ := (hcov (Classical.arbitrary S.obj.left)).choose
    let x := (globalRep g hv G0 hRigid het hcov R ρ hρ s).val
    let y := pullData[S, W i, g i, a, U] (moveRep[S] p U x)
    chartLevel R ρ hρ G0 i₀ i a (moveLocal (M.representative i) q).data.2 = y.2 := by
  let i₀ := (hcov (Classical.arbitrary S.obj.left)).choose
  let x := (globalRep g hv G0 hRigid het hcov R ρ hρ s).val
  let t := moveRep[S] p U x
  let y := pullData[S, W i, g i, a, U] t
  let y₀ := chartLevel R ρ hρ G0 i₀ i a (moveLocal (M.representative i) q).data.2
  let E := orbitBC R ρ hρ G0 i₀ i a
  have h₁ : t.2.val = E y₀.val :=
    PolarizedCoverDescent.gluedLevel_atChart D C P compatibility h htor
      dualityNaturality polarizationStability g hv G0 hRigid het hcov R ρ hρ i₀ s i a p q
  have h₂ : y.2.val = E.symm t.2.val := rfl
  apply Subtype.ext
  have he : E.symm t.2.val = y₀.val :=
    (congrArg E.symm h₁).trans (E.symm_apply_apply y₀.val)
  exact he.symm.trans h₂.symm

set_option maxHeartbeats 9600000 in
/-- The global class restricts to the specified original class on each chart. -/
theorem PolarizedCoverDescent.gluedClass_restrict
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U)
    (het : ∀ i, Etale (g i).hom.left)
    (hcov : ∀ x : S.obj.left, ∃ (i : K) (y : (W i).obj.left), (g i).hom.left y = x)
    (R : PolarizedDescent M g (datum M g hv G0 hRigid het)) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (s : HarrisGeometricPoint S.obj.left) (i : K) :
    (pull (g i)).app U (globalClass g hv G0 hRigid het hcov R ρ hρ s) = v i := by
  let := auxiliaryStarRing D C
  let i₀ := (hcov (Classical.arbitrary S.obj.left)).choose
  let a := M.point i
  let b := a.comp (g i).hom.left
  let p : fib s ≅ fib b := Classical.choice (geometricPathExists s.hom b.hom s.finiteFibers b.finiteFibers)
  let q : fib a ≅ fib a := Iso.refl _
  let x := globalRep g hv G0 hRigid het hcov R ρ hρ s
  let t := moveRep[S] p U x.val
  let y := pullData[S, W i, g i, a, U] t
  let z := moveLocal (M.representative i) q
  have hAt : (globalClass g hv G0 hRigid het hcov R ρ hρ s).val b =
      classOf[S, b] t x.property.1 x.property.2 :=
    extension_evaluate_classOf D C P compatibility h htor p x.val x.property.1 x.property.2
  obtain ⟨hy, hyn, hPull⟩ := geometricFamilyPointPullback_classOf D C P.preservation
    P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
    P.universality dualityNaturality polarizationStability compatibility h htor (g i).hom.left
    S.obj.hom (W i).obj.hom (Over.w (g i).hom) S.property.lieNaturality
    S.property.torsionUnits (W i).property.torsionUnits (duals (g i))
    S.property.pairAdditivity (W i).property.pairAdditivity a t x.property.1 x.property.2
  have hLev : chartLevel R ρ hρ G0 i₀ i a z.data.2 = y.2 :=
    PolarizedCoverDescent.gluedRepresentative_levelAtChart D C P compatibility h htor
      dualityNaturality polarizationStability g hv G0 hRigid het hcov R ρ hρ s i a p q
  let e := (actionIso R ρ hρ i).symm
  let r := PolarizedCoverDescent.exists_chartPolarizationMultiple D C P compatibility h htor
    dualityNaturality polarizationStability R ρ hρ G0 i₀ i
  have hSame : classified z = classOf[W i, a] y hy hyn :=
    (HarrisNumericalWeilLevel.classOf_eq_iff D C hΦ P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality
      (D.harrisTaylorReflexStructure C (W i).obj.hom) compatibility h a.hom a.finiteFibers htor
      (W i).property.torsionUnits (W i).property.pairAdditivity L (W i).obj.hom
      z.data y z.good hy z.numerical hyn).mpr ⟨r.choose, e, r.choose_spec.2, hLev⟩
  have hz : classified z = (v i).val a :=
    CompactTateCMRepresentative.pointMap_class D C P compatibility h htor
      (M.representative i) (v i) (M.represents i) q
  apply (eval[W i, a] U).injective
  change (pointPull[S, W i, g i, a]).app U ((globalClass g hv G0 hRigid het hcov R ρ hρ s).val b) = _
  exact (congrArg ((pointPull[S, W i, g i, a]).app U) hAt).trans
    (hPull.trans (hSame.symm.trans hz))

end CompactTateCMDescentFamily

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
