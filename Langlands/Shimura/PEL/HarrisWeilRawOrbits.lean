import Langlands.Shimura.PEL.HarrisTaylorCMPolarizedUnpointedPresheaf
import Langlands.AbelianScheme.Tate.ContinuousWeilFrameMonodromy
import Langlands.AbelianScheme.PolarizedFiniteLevel.Data
import Langlands.AbelianScheme.Tate.WeilAdelicLevelTransport
import Langlands.AlgebraicGeometry.FiniteEtale.DiscreteActionRealization

/-! # Raw Harris Weil orbits and their geometric paths -/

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
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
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
local notation "PObj" Z:max => PositivePolarizedAction D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := Z)
local notation "H" => ScalarExtensionSimilitudes A A (Global.FiniteAdeles ℚ) (D.harrisHodgePELForm C)
local notation "level" U:max => ((hodgeLevelFunctor D C).obj U).toSubgroup
local notation "fib" a:max => fiberFunctor (HarrisGeometricPoint.hom a) (HarrisGeometricPoint.finiteFibers a)
local notation "π" a:max => FundamentalGroup (HarrisGeometricPoint.hom a) (HarrisGeometricPoint.finiteFibers a)

variable {S : AdmissibleCMBaseCategory D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality}
  (X : PositivePolarizedAction D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := S.obj.left))
  (U : HarrisLevel D)

local notation "Frame" a:max => letI := auxiliaryStarRing D C
  Tate.WeilAdelicFrame P.preservation P.composition P.unitCoherence P.associativity P.comparison
    P.symmetry P.stability X.hasDual X.geometry X.inversePoincare X.evaluation compatibility
    X.polarization h X.actionObj.action A (D.harrisHodgePELForm C) (HarrisGeometricPoint.hom a)
local notation "rightAction" a:max => letI := auxiliaryStarRing D C
  Tate.weilAdelicFrameRightAction P.preservation P.composition P.unitCoherence P.associativity P.comparison
    P.symmetry P.stability X.hasDual X.geometry X.inversePoincare X.evaluation compatibility
    X.polarization h X.actionObj.action A (D.harrisHodgePELForm C) (HarrisGeometricPoint.hom a)
local notation "leftAction" a:max => letI := auxiliaryStarRing D C
  Tate.weilAdelicFrameMonodromyAction P.preservation P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability compatibility rationalWeilGeometricTransport X.hasDual X.geometry
    X.inversePoincare X.evaluation X.polarization h X.actionObj.action A (D.harrisHodgePELForm C)
    (HarrisGeometricPoint.hom a) (HarrisGeometricPoint.finiteFibers a) htor S.property.torsionUnits
local notation "actionsComm" a:max => letI := auxiliaryStarRing D C
  Tate.weilAdelicFrameActionsComm P.preservation P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability compatibility rationalWeilGeometricTransport X.hasDual X.geometry
    X.inversePoincare X.evaluation X.polarization h X.actionObj.action A (D.harrisHodgePELForm C)
    (HarrisGeometricPoint.hom a) (HarrisGeometricPoint.finiteFibers a) htor S.property.torsionUnits

/-- A raw Harris level orbit at a geometric point of an actual polarized action. -/
abbrev HarrisWeilRawOrbit (a : HarrisGeometricPoint S.obj.left) : Type :=
  letI : MulAction Hᵐᵒᵖ (Frame a) := rightAction a
  RightOrbit (Frame a) (level U)

local notation "Raw" => HarrisWeilRawOrbit D C P compatibility h X U

/-- The original geometric monodromy action on the raw orbit set. -/
@[instance_reducible] def harrisWeilRawOrbitMonodromy (a : HarrisGeometricPoint S.obj.left) :
    MulAction (π a) (Raw a) := by
  letI : MulAction Hᵐᵒᵖ (Frame a) := rightAction a
  letI : MulAction (π a) (Frame a) := leftAction a
  letI : SMulCommClass (π a) Hᵐᵒᵖ (Frame a) := actionsComm a
  infer_instance

local notation "monodromy" => harrisWeilRawOrbitMonodromy D C P compatibility h htor X U
local notation "framePath" => letI := auxiliaryStarRing D C
  Tate.weilAdelicFrameTransport P.preservation P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability compatibility rationalWeilGeometricTransport X.hasDual X.geometry
    X.inversePoincare X.evaluation X.polarization h X.actionObj.action A (D.harrisHodgePELForm C)
    htor S.property.torsionUnits

/-- Transport all raw orbits along a path using the actual Weil frame comparison. -/
def harrisWeilRawOrbitPath {a b : HarrisGeometricPoint S.obj.left} (p : fib a ≅ fib b) :
    Raw a ≃ Raw b := by
  let := auxiliaryStarRing D C
  letI : MulAction Hᵐᵒᵖ (Frame a) := rightAction a
  letI : MulAction Hᵐᵒᵖ (Frame b) := rightAction b
  exact RightOrbit.equiv (level U) (framePath p)
    (Tate.weilAdelicFrameTransport_right P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability compatibility rationalWeilGeometricTransport
      X.hasDual X.geometry X.inversePoincare X.evaluation X.polarization h X.actionObj.action A
      (D.harrisHodgePELForm C) htor S.property.torsionUnits p)

local notation "orbitPath" => harrisWeilRawOrbitPath D C P compatibility h htor X U

/-- Successive paths transport the raw orbit by their composite path. -/
theorem harrisWeilRawOrbitPath_trans {a b c : HarrisGeometricPoint S.obj.left}
    (p : fib a ≅ fib b) (q : fib b ≅ fib c) (y : Raw a) :
    orbitPath (p ≪≫ q) y = orbitPath q (orbitPath p y) := by
  let := auxiliaryStarRing D C
  let : MulAction Hᵐᵒᵖ (Frame c) := rightAction c
  obtain ⟨eta, rfl⟩ := Quotient.exists_rep y
  exact congrArg (RightOrbit.mk (level U))
    (Tate.weilAdelicFrameTransport_trans P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability compatibility rationalWeilGeometricTransport
      X.hasDual X.geometry X.inversePoincare X.evaluation X.polarization h X.actionObj.action A
      (D.harrisHodgePELForm C) htor S.property.torsionUnits p q eta)

/-- The reverse path induces the inverse equivalence of raw orbit sets. -/
theorem harrisWeilRawOrbitPath_symm {a b : HarrisGeometricPoint S.obj.left} (p : fib a ≅ fib b) :
    (orbitPath p).symm = orbitPath p.symm := by
  let := auxiliaryStarRing D C
  let : MulAction Hᵐᵒᵖ (Frame a) := rightAction a
  apply Equiv.ext
  intro y
  obtain ⟨eta, rfl⟩ := Quotient.exists_rep y
  exact congrArg (fun e : Frame b ≃ Frame a => RightOrbit.mk (level U) (e eta))
    (Tate.weilAdelicFrameTransport_symm P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability compatibility rationalWeilGeometricTransport
      X.hasDual X.geometry X.inversePoincare X.evaluation X.polarization h X.actionObj.action A
      (D.harrisHodgePELForm C) htor S.property.torsionUnits p)

/-- Transport along a loop is the original action of that loop. -/
theorem harrisWeilRawOrbitPath_aut {a : HarrisGeometricPoint S.obj.left} (g : π a) (y : Raw a) :
    let := monodromy a
    orbitPath g.asIso y = g • y := by
  let := auxiliaryStarRing D C
  let : MulAction Hᵐᵒᵖ (Frame a) := rightAction a
  let : MulAction (π a) (Frame a) := leftAction a
  let : SMulCommClass (π a) Hᵐᵒᵖ (Frame a) := actionsComm a
  obtain ⟨eta, rfl⟩ := Quotient.exists_rep y
  apply congrArg (RightOrbit.mk (level U))
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  exact DFunLike.congr_fun (Tate.rationalTransport_aut htor (letI := auxiliaryStarRing D C
    X.actionObj.abelianScheme) (fun _ => True) S.property.torsionUnits g) (eta.1 v)

/-- An original raw Harris orbit action has a realization by finite étale orbit covers. -/
def harrisWeilRawOrbitRealization (a : HarrisGeometricPoint S.obj.left) :
    letI := monodromy a
    DiscreteActionRealization a.hom a.finiteFibers (Raw a) := by
  let := auxiliaryStarRing D C
  letI := monodromy a
  let σ := (D.harrisHodgePELAlgebra C).toSecondKindInvolution.rationalInvolution
  let : IsSimpleRing A := D.simple
  apply DiscreteActionRealization.ofOpenStabilizers a.hom a.finiteFibers (Raw a)
  exact Tate.weilAdelicFrameOrbit_stabilizer_isOpen P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability compatibility X.hasDual X.geometry
    X.inversePoincare X.evaluation X.polarization h X.actionObj.action A (D.harrisHodgePELForm C)
    a.hom σ (hodgeRationalPELConditions D C) a.finiteFibers htor S.property.torsionUnits
    ((hodgeLevelFunctor D C).obj U)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
