import Langlands.Shimura.PEL.HarrisTaylorCMCompactPolarizedCharts
import Langlands.Shimura.PEL.HarrisWeilRawOrbits
import Langlands.AbelianScheme.Tate.WeilPathBaseChange

/-! # Actual level comparisons on the original Harris CM charts -/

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

local notation "PObj" Z:max => PositivePolarizedAction D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := Z)
local notation "dual" X:max => letI := auxiliaryStarRing D C
  PolarizedWeilLevel.PolarizedAction.dualWitness P (X)
local notation "act" X:max => letI := auxiliaryStarRing D C; (X).actionObj
local notation "pol" X:max => letI := auxiliaryStarRing D C; (X).polarization
local notation "changedDualData" => unpointedPullbackDualData D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})

namespace CompactTateCMDescentFamily

local notation "PolarizedDescent" => PolarizedCoverDescent D C P compatibility h htor
local notation "actionAt" => PolarizedCoverDescent.actionAtChart D C P compatibility h htor
local notation "actionIso" => PolarizedCoverDescent.actionIsoAtChart D C P compatibility h htor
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

set_option maxHeartbeats 4800000 in
/-- The inverse chart comparison carries the original fixed level to the
restriction of the polarized action on the descended scheme. -/
def PolarizedCoverDescent.chartLevelIso
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAbelian D C P compatibility h htor M).toGrp}
    (R : PolarizedDescent M g d) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (i₀ i : K)
    (a : HarrisGeometricPoint (W i).obj.left) :
    HLevel (W i) a U (orig M i) ≃ HLevel (W i) a U (positiveAt R ρ hρ G0 i₀ i) := by
  let := auxiliaryStarRing D C
  let X := orig M i
  let Y := positiveAt R ρ hρ G0 i₀ i
  let Hq := PolarizedCoverDescent.exists_chartPolarizationMultiple D C P compatibility h htor
    dualityNaturality polarizationStability R ρ hρ G0 i₀ i
  exact PolarizedWeilLevel.levelIso P.preservation P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability P.square P.universality compatibility h A
    (D.harrisHodgePELForm C) a.hom a.finiteFibers htor (W i).property.torsionUnits
    (W i).property.pairAdditivity X Y (level U) Hq.choose (actionIso R ρ hρ i).symm Hq.choose_spec.2

set_option maxHeartbeats 3600000 in
/-- Regard a raw orbit on the chart pullback as an orbit of the global
polarized action at the image geometric point. -/
def PolarizedCoverDescent.chartRawOrbitEquiv
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAbelian D C P compatibility h htor M).toGrp}
    (R : PolarizedDescent M g d) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (i₀ i : K)
    (a : HarrisGeometricPoint (W i).obj.left) :
    Raw (positiveAt R ρ hρ G0 i₀ i) U a ≃
      Raw (positiveAction R ρ hρ dualityNaturality G0 i₀) U (a.comp (g i).hom.left) := by
  let := auxiliaryStarRing D C
  let X := positiveAction R ρ hρ dualityNaturality G0 i₀
  let Y := positiveAt R ρ hρ G0 i₀ i
  exact Tate.weilAdelicFrameRightOrbitBaseChange (g i).hom.left R.abelian
    P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
    P.stability P.universality X.hasDual X.geometry X.inversePoincare X.evaluation
    Y.hasDual Y.geometry Y.inversePoincare Y.evaluation compatibility X.polarization h ρ
    A (D.harrisHodgePELForm C) a.hom (Sub U)

local notation "orbitBC" => PolarizedCoverDescent.chartRawOrbitEquiv D C P compatibility h htor
  dualityNaturality polarizationStability

set_option maxHeartbeats 4800000 in
/-- The actual raw chart orbit comparison intertwines the test group with
its map to the fundamental group of the base. -/
theorem PolarizedCoverDescent.chartRawOrbitEquiv_smul
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAbelian D C P compatibility h htor M).toGrp}
    (R : PolarizedDescent M g d) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (i₀ i : K)
    (a : HarrisGeometricPoint (W i).obj.left) (σ : π a) :
    let X := positiveAction R ρ hρ dualityNaturality G0 i₀
    let Y := positiveAt R ρ hρ G0 i₀ i
    let a' := a.comp (g i).hom.left
    let := monodromy X U a'
    let := monodromy Y U a
    ∀ q : Raw Y U a, orbitBC R ρ hρ G0 i₀ i a (σ • q) =
      fundamentalGroupMap (g i).hom.left a.hom a'.hom rfl a.finiteFibers a'.finiteFibers σ •
        orbitBC R ρ hρ G0 i₀ i a q := by
  let := auxiliaryStarRing D C
  let X := positiveAction R ρ hρ dualityNaturality G0 i₀
  let Y := positiveAt R ρ hρ G0 i₀ i
  let b := (g i).hom.left
  let a' := a.comp b
  let := monodromy X U a'
  let := monodromy Y U a
  dsimp only
  intro q
  obtain ⟨eta, rfl⟩ := Quotient.exists_rep q
  let G := ScalarExtensionSimilitudes A A (Global.FiniteAdeles ℚ) (D.harrisHodgePELForm C)
  let : MulAction Gᵐᵒᵖ (Tate.WeilAdelicFrame P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability X.hasDual X.geometry X.inversePoincare
    X.evaluation compatibility X.polarization h ρ A (D.harrisHodgePELForm C) a'.hom) :=
    Tate.weilAdelicFrameRightAction P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability X.hasDual X.geometry X.inversePoincare
      X.evaluation compatibility X.polarization h ρ A (D.harrisHodgePELForm C) a'.hom
  exact congrArg (RightOrbit.mk (Sub U))
    (Tate.weilAdelicFrameBaseChange_monodromy b R.abelian P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.universality
      X.hasDual X.geometry X.inversePoincare X.evaluation Y.hasDual Y.geometry Y.inversePoincare
      Y.evaluation compatibility X.polarization h ρ A (D.harrisHodgePELForm C) a.hom a.finiteFibers
      a'.finiteFibers htor S.property.torsionUnits (W i).property.torsionUnits σ eta)

set_option maxHeartbeats 4800000 in
/-- Transport raw chart orbits along a chart path or along its pushforward
in the global polarized action. -/
theorem PolarizedCoverDescent.chartRawOrbitEquiv_path
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAbelian D C P compatibility h htor M).toGrp}
    (R : PolarizedDescent M g d) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (i₀ i : K)
    {a t : HarrisGeometricPoint (W i).obj.left} (p : fib a ≅ fib t) :
    let X := positiveAction R ρ hρ dualityNaturality G0 i₀
    let Y := positiveAt R ρ hρ G0 i₀ i
    let b := (g i).hom.left
    let a' := a.comp b
    let t' := t.comp b
    ∀ q : Raw Y U a, orbitBC R ρ hρ G0 i₀ i t (orbitPath Y U p q) =
      orbitPath X U (pathPushforward b a'.finiteFibers t'.finiteFibers p) (orbitBC R ρ hρ G0 i₀ i a q) := by
  let := auxiliaryStarRing D C
  let X := positiveAction R ρ hρ dualityNaturality G0 i₀
  let Y := positiveAt R ρ hρ G0 i₀ i
  let b := (g i).hom.left
  let a' := a.comp b
  let t' := t.comp b
  dsimp only
  intro q
  obtain ⟨eta, rfl⟩ := Quotient.exists_rep q
  let G := ScalarExtensionSimilitudes A A (Global.FiniteAdeles ℚ) (D.harrisHodgePELForm C)
  let : MulAction Gᵐᵒᵖ (Tate.WeilAdelicFrame P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability X.hasDual X.geometry X.inversePoincare
    X.evaluation compatibility X.polarization h ρ A (D.harrisHodgePELForm C) t'.hom) :=
    Tate.weilAdelicFrameRightAction P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability X.hasDual X.geometry X.inversePoincare
      X.evaluation compatibility X.polarization h ρ A (D.harrisHodgePELForm C) t'.hom
  exact congrArg (RightOrbit.mk (Sub U))
    (Tate.weilAdelicFrameBaseChange_transport b R.abelian P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.universality
      X.hasDual X.geometry X.inversePoincare X.evaluation Y.hasDual Y.geometry Y.inversePoincare
      Y.evaluation compatibility X.polarization h ρ A (D.harrisHodgePELForm C)
      htor a'.finiteFibers t'.finiteFibers S.property.torsionUnits (W i).property.torsionUnits p eta)

end CompactTateCMDescentFamily

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
