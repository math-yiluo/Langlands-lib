import Langlands.Shimura.PEL.HarrisTaylorCMCompactChartOrbitOverlap

/-! # The descended fixed Harris CM level orbit -/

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

namespace CompactTateCMDescentFamily

local notation "PolarizedDescent" => PolarizedCoverDescent D C P compatibility h htor
local notation "actionAt" => PolarizedCoverDescent.actionAtChart D C P compatibility h htor
local notation "positiveAction" => PolarizedCoverDescent.polarizedAction D C P compatibility h htor
local notation "positiveAt" => PolarizedCoverDescent.positiveActionAtChart D C P compatibility h htor
  dualityNaturality polarizationStability
local notation "level" U:max => (hodgeLevelFunctor D C).obj U
local notation "fib" a:max => fiberFunctor (HarrisGeometricPoint.hom a) (HarrisGeometricPoint.finiteFibers a)
local notation "π" a:max => FundamentalGroup (HarrisGeometricPoint.hom a) (HarrisGeometricPoint.finiteFibers a)
local notation "HLevel" Z:max a:max U:max X:max => letI := auxiliaryStarRing D C
  (PolarizedWeilLevel.levelTower P.preservation P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability P.square P.universality compatibility h A
    (D.harrisHodgePELForm C) (HarrisGeometricPoint.hom a) (HarrisGeometricPoint.finiteFibers a)
    htor (Z).property.torsionUnits X).obj (level U)
local notation "Raw" X:max U:max a:max => HarrisWeilRawOrbit D C P compatibility h X U a
local notation "monodromy" X:max U:max a:max => harrisWeilRawOrbitMonodromy D C P
  compatibility h htor X U a

local notation "chartLevel" => PolarizedCoverDescent.chartLevelIso D C P compatibility h htor
  dualityNaturality polarizationStability
local notation "orbitBC" => PolarizedCoverDescent.chartRawOrbitEquiv D C P compatibility h htor
  dualityNaturality polarizationStability
local notation "move" => CompactTateCMRepresentative.pointMap D C P compatibility h htor
local notation "Xof" R:max ρ:max hρ:max GG:max i₀:max => positiveAction R ρ hρ dualityNaturality GG i₀
local notation "Realization" X:max U:max s:max => letI := monodromy X U s
  DiscreteActionRealization (HarrisGeometricPoint.hom s) (HarrisGeometricPoint.finiteFibers s) (Raw X U s)
local notation "pointOrbit[" V "]" => harrisWeilRawOrbitPointEquiv D C P compatibility h htor (S := V)

local notation "chartMap" => PolarizedCoverDescent.chartOrbitMap D C P compatibility h htor
  dualityNaturality polarizationStability
local notation "connectedClasses" => unpointedClassTowerPresheaf D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality polarizationStability compatibility h htor
local notation "rigidity" U:max => CMGeometricCoarseRigidity D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h htor U
local notation "datum" => coverDatum D C P compatibility h htor dualityNaturality polarizationStability

local notation "orbitPath[" V "]" => harrisWeilRawOrbitPath D C P compatibility h htor (S := V)

private abbrev sectionRestrict {S T : Scheme.{0}} (b : T ⟶ S) : Over.mk b ⟶ Over.mk (𝟙 S) :=
  Over.homMk (U := Over.mk b) (V := Over.mk (𝟙 S)) b (Category.comp_id b)

set_option maxHeartbeats 4800000 in
private def gluedSection
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U)
    (het : ∀ i, Etale (g i).hom.left)
    (hcov : ∀ x : S.obj.left, ∃ (i : K) (y : (W i).obj.left), (g i).hom.left y = x)
    (R : PolarizedDescent M g (datum M g hv G0 hRigid het)) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (i₀ : K) {s : HarrisGeometricPoint S.obj.left} (Q : Realization (Xof R ρ hρ G0 i₀) U s) :
    let := monodromy (Xof R ρ hρ G0 i₀) U s
    {l : Over.mk (𝟙 S.obj.left) ⟶ Q.over //
      ∀ i, sectionRestrict (g i).hom.left ≫ l = chartMap R ρ hρ G0 i₀ Q i} := by
  let := monodromy (Xof R ρ hρ G0 i₀) U s
  let V (i : K) := (W i).obj.left
  let _ : ∀ i, IsLocallyNoetherian (V i) := fun i => (W i).property.locallyNoetherian
  exact Q.glueTestMaps (W := V) (fun i => (g i).hom.left) het hcov
    (chartMap R ρ hρ G0 i₀ Q)
    (PolarizedCoverDescent.chartOrbitMaps_match D C P compatibility h htor
      dualityNaturality polarizationStability g hv G0 hRigid het R ρ hρ i₀ Q)

local notation "glue" => gluedSection D C P compatibility h htor dualityNaturality polarizationStability
local notation "realization[" V "]" => harrisWeilRawOrbitRealization D C P compatibility h htor (S := V)

set_option maxHeartbeats 4800000 in
/-- The global fixed level of the descended positive polarized action. -/
def PolarizedCoverDescent.gluedLevel
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U)
    (het : ∀ i, Etale (g i).hom.left)
    (hcov : ∀ x : S.obj.left, ∃ (i : K) (y : (W i).obj.left), (g i).hom.left y = x)
    (R : PolarizedDescent M g (datum M g hv G0 hRigid het)) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (i₀ : K) (s : HarrisGeometricPoint S.obj.left) : HLevel S s U (Xof R ρ hρ G0 i₀) := by
  let X := Xof R ρ hρ G0 i₀
  let := monodromy X U s
  let Q := realization[S] X U s
  let l := glue g hv G0 hRigid het hcov R ρ hρ i₀ Q
  exact Q.baseFixedElement l.val

local notation "globalLevel" => PolarizedCoverDescent.gluedLevel D C P compatibility h htor
  dualityNaturality polarizationStability

set_option maxHeartbeats 7200000 in
/-- The evaluation of the glued fixed level at a chart point is the raw
image of the original chart level through the inverse polarized comparison. -/
theorem PolarizedCoverDescent.gluedLevel_atChart
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U)
    (het : ∀ i, Etale (g i).hom.left)
    (hcov : ∀ x : S.obj.left, ∃ (i : K) (y : (W i).obj.left), (g i).hom.left y = x)
    (R : PolarizedDescent M g (datum M g hv G0 hRigid het)) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (i₀ : K) (s : HarrisGeometricPoint S.obj.left) (i : K) (a : HarrisGeometricPoint (W i).obj.left)
    (p : fib s ≅ fib (a.comp (g i).hom.left)) (q : fib (M.point i) ≅ fib a) :
    orbitPath[S] (Xof R ρ hρ G0 i₀) U p (globalLevel g hv G0 hRigid het hcov R ρ hρ i₀ s).val =
      orbitBC R ρ hρ G0 i₀ i a (chartLevel R ρ hρ G0 i₀ i a (move (M.representative i) q).data.2).val := by
  let X := Xof R ρ hρ G0 i₀
  let := monodromy X U s
  let Q := realization[S] X U s
  let t := a.comp (g i).hom.left
  let l := glue g hv G0 hRigid het hcov R ρ hρ i₀ Q
  let b := (g i).hom.left
  let k := chartMap R ρ hρ G0 i₀ Q i
  let u := Over.homMk (U := Over.mk t.hom) (V := Over.mk b) a.hom rfl ≫ k
  have hl : Q.testValue b a.hom rfl p k = Q.testValue (𝟙 S.obj.left) t.hom (Category.comp_id _) p l.val :=
    (congrArg (Q.testValue b a.hom rfl p) (l.property i).symm).trans
      (Q.testValue_comp (𝟙 S.obj.left) b (Category.comp_id b) a.hom rfl p l.val)
  have hs : (globalLevel g hv G0 hRigid het hcov R ρ hρ i₀ s).val = Q.testValue b a.hom rfl p k :=
    (Q.baseFixedElement_val p l.val).trans hl.symm
  have he : pointOrbit[S] X U Q t u = orbitPath[S] X U p (Q.testValue b a.hom rfl p k) :=
    harrisWeilRawOrbitPointEquiv_apply D C P compatibility h htor (S := S) X U Q p u
  have hc := PolarizedCoverDescent.chartOrbitMap_eval D C P compatibility h htor dualityNaturality
    polarizationStability R ρ hρ G0 i₀ Q i q
  exact (congrArg (orbitPath[S] X U p) hs).trans (he.symm.trans hc)

end CompactTateCMDescentFamily

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
