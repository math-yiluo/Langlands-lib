import Langlands.Stabilization.Local.TwistedDetection
import Langlands.Stabilization.Local.TwistedEquisingular
import Langlands.Stabilization.Local.TwistedGerm
import Langlands.Stabilization.Local.TwistedMap

/-! # Patching on stable class coordinates from equisingular expansions -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}

/-- Parameterize by the nonempty stable semisimple fibres and keep the
factorization of the locally constant height. -/
structure StableCoordinates (M : SourceSpace F) where
  param : StableClassParameter M
  inhabited : ∀ y, (param.fibre y).Nonempty
  reps : ∀ y, OrbitRepresentatives M.α (param.fibre y)
  height : param.T → HeightImage M.α
  loc : IsLocallyConstant height
  factor : ∀ x, (twistedHeight M.α).height x = height (param.P.value x)

namespace StableCoordinates
variable (A : StableCoordinates M)

def coord : Coordinates M A.param.T :=
  ⟨A.param.P, A.param.jordan, A.reps, A.height, A.loc, A.factor⟩

def centre (dim : TwistedDimensionStatement.{0}) (y : A.param.T) : GermCentre M where
  param := A.param
  c := y
  inhabited := A.inhabited y
  orbits := A.reps y
  finite := (dim A.coord y).1

end StableCoordinates

/-- A local pair of expansions at every Levi parameter, in the same
ambient chart for all parameters. -/
def Expansions (dim : TwistedDimensionStatement.{0}) {t : LocalTriplet X}
    {L : SourceLevi X M} (C : ComparisonInputs t L) (P : ComparisonDomain) (Q : GermPairDomain)
    (A : StableCoordinates M) (B : StableCoordinates X) : Prop :=
  ∀ y, ∃ z, Nonempty (GermRows P Q C (A.centre dim y) (B.centre dim z))

def TwistedPatchingStatement : Prop :=
  ∀ dim : TwistedDimensionStatement.{0},
  TwistedSupportStatement.{0} → TwistedDetectionStatement.{0} →
  TwistedEquisingularStatement → TwistedGermStatement →
  Epsilon.DetectionStatement.{0,0,0,0} → Epsilon.EvaluationStatement.{0,0,0,0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputs t L)
    (P : ComparisonDomain) (Q : GermPairDomain),
    LocalInductionHypotheses (ComparisonAssertion P) t L →
    LocalInductionHypotheses (GermPairAssertion Q) t L →
    ∀ (A : StableCoordinates M) (B : StableCoordinates X), Expansions dim C P Q A B →
    ∀ θ : X.tests.Q →ₗ[ℂ] (sourceChart M).almost.Q,
    Epsilon.Away (chart M) X.tests A.coord.index B.coord.index (exceptional t B.param.P.value)
      L.L.regular C.invariant.integral (C.E.integral C.stable) θ →
    (∀ f : X.tests.Q, f ∈ tests t B.param.P.value ↔ Admissible t f) ∧
    Epsilon.Realizes (chart M) X.tests A.coord.index B.coord.index (exceptional t B.param.P.value)
      L.L.regular C.invariant.integral (C.E.integral C.stable) A.coord.param θ (epsilon C B.coord) ∧
    (∀ y, ∀ τ ∈ sourceOver M (A.param.fibre y), ∀ f : tests t B.param.P.value,
      τ ((sourceChart M).component (A.height y) (epsilon C B.coord f)) =
        C.E.integral C.stable τ f.val - C.invariant.integral τ f.val) ∧
    ∀ δ ∈ sourceGeom M,
      Function.HasFiniteSupport (fun a => δ.comp ((sourceChart M).component a)) ∧
      ∀ f : tests t B.param.P.value,
        (∑ᶠ a, δ.comp ((sourceChart M).component a)) (epsilon C B.coord f) =
          C.E.integral C.stable δ f.val - C.invariant.integral δ f.val

end Langlands.Stabilization.Local.Twisted
