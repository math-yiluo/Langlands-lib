import Langlands.Shimura.PEL.HarrisTaylorCMCompactChartLevels
import Langlands.Shimura.PEL.HarrisWeilRawOrbitTests

/-! # The maps of the original Harris CM charts into the orbit realization -/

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
local notation "orig" M:max i:max => ((M).representative (i)).data.1
local notation "level" U:max => (hodgeLevelFunctor D C).obj U
local notation "Sub" U:max => ((hodgeLevelFunctor D C).obj U).toSubgroup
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
local notation "orbitPath" => harrisWeilRawOrbitPath D C P compatibility h htor

local notation "actionIso" => PolarizedCoverDescent.actionIsoAtChart D C P compatibility h htor
local notation "chartLevel" => PolarizedCoverDescent.chartLevelIso D C P compatibility h htor
  dualityNaturality polarizationStability
local notation "orbitBC" => PolarizedCoverDescent.chartRawOrbitEquiv D C P compatibility h htor
  dualityNaturality polarizationStability
local notation "move" => CompactTateCMRepresentative.pointMap D C P compatibility h htor
local notation "Xof" R:max ρ:max hρ:max GG:max i₀:max => positiveAction R ρ hρ dualityNaturality GG i₀
local notation "Realization" X:max U:max s:max => letI := monodromy X U s
  DiscreteActionRealization (HarrisGeometricPoint.hom s) (HarrisGeometricPoint.finiteFibers s) (Raw X U s)
local notation "pointOrbit" => harrisWeilRawOrbitPointEquiv D C P compatibility h htor
local notation "anchoredLevel" R:max ρ:max hρ:max GG:max i₀:max i:max M:max =>
  chartLevel R ρ hρ GG i₀ i ((M).point (i)) ((M).representative (i)).data.2
local notation "imagePath" => fun {Z : Scheme.{0}} [ConnectedSpace Z] [IsLocallyNoetherian Z]
    (s t : HarrisGeometricPoint Z) =>
  Classical.choice (geometricPathExists s.hom t.hom s.finiteFibers t.finiteFibers)

set_option maxHeartbeats 4800000 in
/-- The transformed chart level follows the original level under path transport. -/
theorem PolarizedCoverDescent.chartLevelIso_raw_path
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAbelian D C P compatibility h htor M).toGrp}
    (R : PolarizedDescent M g d) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (i₀ i : K)
    {a : HarrisGeometricPoint (W i).obj.left} (p : fib (M.point i) ≅ fib a) :
    (harrisWeilRawOrbitPath D C P compatibility h htor (S := W i) (positiveAt R ρ hρ G0 i₀ i) U p
      (anchoredLevel R ρ hρ G0 i₀ i M).val) =
        (chartLevel R ρ hρ G0 i₀ i a (move (M.representative i) p).data.2).val := by
  let := auxiliaryStarRing D C
  let X := orig M i
  let Y := positiveAt R ρ hρ G0 i₀ i
  let Hq := PolarizedCoverDescent.exists_chartPolarizationMultiple D C P compatibility h htor
    dualityNaturality polarizationStability R ρ hρ G0 i₀ i
  let e := (actionIso R ρ hρ i).symm
  exact congrArg (fun y : HLevel (W i) a U Y => y.val)
    (Tate.weilAdelicLevelIsogeny_transport P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability X.hasDual Y.hasDual X.geometry
      Y.geometry X.inversePoincare X.evaluation Y.inversePoincare Y.evaluation
      ((W i).property.pairAdditivity X Y) X.polarization Y.polarization compatibility
      rationalWeilFunctoriality rationalWeilGeometricTransport h X.actionObj.action
      Y.actionObj.action A (D.harrisHodgePELForm C) (M.point i).hom (M.point i).finiteFibers
      htor (W i).property.torsionUnits (Sub U) Hq.choose (RationalAlgebraAction.underlyingIso e)
      (RationalAlgebraAction.intertwines e.hom) Hq.choose_spec.2 p (M.representative i).data.2)

set_option maxHeartbeats 4800000 in
/-- The transformed chart orbit at its anchor is fixed by the test group. -/
def PolarizedCoverDescent.chartFixedRawOrbit
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAbelian D C P compatibility h htor M).toGrp}
    (R : PolarizedDescent M g d) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (i₀ i : K) :
    let X := Xof R ρ hρ G0 i₀
    let a := M.point i
    let t := a.comp (g i).hom.left
    let := monodromy X U t
    {y : Raw X U t // ∀ σ : π a, fundamentalGroupMap (g i).hom.left
      a.hom t.hom rfl a.finiteFibers t.finiteFibers σ • y = y} := by
  let a := M.point i
  let X := Xof R ρ hρ G0 i₀
  let Y := positiveAt R ρ hρ G0 i₀ i
  let t := a.comp (g i).hom.left
  let := monodromy X U t
  let := monodromy Y U a
  let q := anchoredLevel R ρ hρ G0 i₀ i M
  refine ⟨orbitBC R ρ hρ G0 i₀ i a q.val, fun σ => ?_⟩
  exact (PolarizedCoverDescent.chartRawOrbitEquiv_smul D C P compatibility h htor dualityNaturality
    polarizationStability R ρ hρ G0 i₀ i a σ q.val).symm.trans
      (congrArg (orbitBC R ρ hρ G0 i₀ i a) (q.property σ))

local notation "fixedOnChart" => PolarizedCoverDescent.chartFixedRawOrbit D C P compatibility h htor
  dualityNaturality polarizationStability

set_option maxHeartbeats 4800000 in
/-- The map from an original chart to the scheme realizing the global raw orbits. -/
def PolarizedCoverDescent.chartOrbitMap
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAbelian D C P compatibility h htor M).toGrp}
    (R : PolarizedDescent M g d) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (i₀ : K)
    {s : HarrisGeometricPoint S.obj.left} (Q : Realization (Xof R ρ hρ G0 i₀) U s) (i : K) :
    let := monodromy (Xof R ρ hρ G0 i₀) U s
    Over.mk (g i).hom.left ⟶ Q.over :=
  harrisWeilRawOrbitTestHom D C P compatibility h htor (Xof R ρ hρ G0 i₀) U Q
    (g i).hom.left (M.point i) (imagePath s ((M.point i).comp (g i).hom.left))
    (fixedOnChart R ρ hρ G0 i₀ i)

local notation "chartMap" => PolarizedCoverDescent.chartOrbitMap D C P compatibility h htor
  dualityNaturality polarizationStability

set_option maxHeartbeats 4800000 in
/-- At any geometric chart point, evaluation of the map is the original
transported level after the polarized comparison and base change. -/
theorem PolarizedCoverDescent.chartOrbitMap_eval
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAbelian D C P compatibility h htor M).toGrp}
    (R : PolarizedDescent M g d) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (i₀ : K)
    {s : HarrisGeometricPoint S.obj.left} (Q : Realization (Xof R ρ hρ G0 i₀) U s) (i : K)
    {a : HarrisGeometricPoint (W i).obj.left} (p : fib (M.point i) ≅ fib a) :
    let X := Xof R ρ hρ G0 i₀
    let b := (g i).hom.left
    let t := a.comp b
    let := monodromy X U s
    pointOrbit X U Q t (Over.homMk (U := Over.mk t.hom) (V := Over.mk b) a.hom rfl ≫
      chartMap R ρ hρ G0 i₀ Q i) =
      orbitBC R ρ hρ G0 i₀ i a (chartLevel R ρ hρ G0 i₀ i a (move (M.representative i) p).data.2).val := by
  let X := Xof R ρ hρ G0 i₀
  let b := (g i).hom.left
  let anchor := M.point i
  let t := a.comp b
  let := monodromy X U s
  let q := anchoredLevel R ρ hρ G0 i₀ i M
  let e := pathPushforward b (anchor.comp b).finiteFibers t.finiteFibers p
  have he : pointOrbit X U Q t (Over.homMk (U := Over.mk t.hom) (V := Over.mk b) a.hom rfl ≫
      chartMap R ρ hρ G0 i₀ Q i) = orbitPath X U e (orbitBC R ρ hρ G0 i₀ i anchor q.val) :=
    harrisWeilRawOrbitTestHom_eval D C P compatibility h htor X U Q b anchor
      (imagePath s (anchor.comp b)) (fixedOnChart R ρ hρ G0 i₀ i) p
  have hb := PolarizedCoverDescent.chartRawOrbitEquiv_path D C P compatibility h htor dualityNaturality
    polarizationStability R ρ hρ G0 i₀ i p q.val
  have hl := PolarizedCoverDescent.chartLevelIso_raw_path D C P compatibility h htor dualityNaturality
    polarizationStability R ρ hρ G0 i₀ i p
  exact he.trans (hb.symm.trans (congrArg (orbitBC R ρ hρ G0 i₀ i a) hl))

end CompactTateCMDescentFamily

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
