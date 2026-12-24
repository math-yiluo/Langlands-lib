import Langlands.Stabilization.Local.TwistedSupport

/-! # The nonarchimedean local map on twisted orbital quotients -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe z w r
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {Y : Type z} [TopologicalSpace Y]
  {Z : Type w} [TopologicalSpace Z]

/-- The almost compact orbital class recovered from the two weighted rows. -/
def epsilon (C : ComparisonInputs t L) (B : Coordinates X Z) :
    tests t B.P.value →ₗ[ℂ] (sourceChart M).almost.Q :=
  Epsilon.epsilon (chart M) X.tests B.index (exceptional t B.P.value) L.L.regular
    C.invariant.integral (C.E.integral C.stable)

/-- Local inputs for the comparison. Openness of the nonvanishing locus
allows the orbital measures to be rescaled at individual regular points. -/
structure LocalData (C : ComparisonInputs t L) (A : Coordinates M Y) (B : Coordinates X Z) where
  E : Set Y
  regular : ∀ i ∈ L.L.regular, A.index i ∈ E
  dense : Dense L.L.regular
  nonzero : ∀ f : M.tests.Q, IsOpen {i : Regular M.α | M.tests.eval i f ≠ 0}
  finite : ∀ y, FiniteDimensional ℂ (LocalTests M.tests (regularNear M.tests A.index {y}))
  germs : ∀ y, Epsilon.GermData.{0,0,z,w,r} M.tests X.tests A.index y E B.index
    (exceptional t B.P.value) C.invariant.integral (C.E.integral C.stable)

/-- The vanishing condition over the exceptional geometric classes, with
arbitrary unipotent parts of the points in the support. -/
def Admissible (t : LocalTriplet X) (f : X.tests.Q) : Prop :=
  Special t → ∀ e ∈ thetaF X, ∀ δ ∈ sourceOver X
    {s | TwistedSemisimple X.α s ∧ geometricConjugate X.α e s}, δ f = 0

def TwistedMapStatement : Prop :=
  TwistedSupportStatement.{z} → TwistedSupportStatement.{w} → Epsilon.ExceptionalStatement.{0,0,z} →
  Epsilon.EpsilonGermStatement.{0,0,z,w,r} → Epsilon.EpsilonPatchStatement.{0,0,0,z} →
  Epsilon.EpsilonEvaluationStatement.{0,0,0,z} → Epsilon.EpsilonMapStatement.{0,0,0,z,w,r} →
  QuotientStatement.{0,0} → OrdinaryShalikaLaws.{0,0,z} → OrdinaryShalikaLaws.{0,0,w} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputs t L)
    {Y : Type z} [TopologicalSpace Y] [ZeroDimensionalSpace Y] [T2Space Y]
    {Z : Type w} [TopologicalSpace Z] [ZeroDimensionalSpace Z] [T2Space Z]
    (A : Coordinates M Y) (B : Coordinates X Z),
    (Special t → SeparatesTheta X B.P.value) → LocalData.{z,w,r} C A B →
    ∀ θ : X.tests.Q →ₗ[ℂ] (sourceChart M).almost.Q,
    Epsilon.Away (chart M) X.tests A.index B.index (exceptional t B.P.value) L.L.regular
      C.invariant.integral (C.E.integral C.stable) θ →
    (∀ f : X.tests.Q, f ∈ tests t B.P.value ↔ Admissible t f) ∧
    Epsilon.Realizes (chart M) X.tests A.index B.index (exceptional t B.P.value) L.L.regular
      C.invariant.integral (C.E.integral C.stable) A.param θ (epsilon C B) ∧
    ∀ δ ∈ sourceGeom M,
      Function.HasFiniteSupport (fun a => δ.comp ((sourceChart M).component a)) ∧
      ∀ f : tests t B.P.value,
        (∑ᶠ a, δ.comp ((sourceChart M).component a)) (epsilon C B f) =
          C.E.integral C.stable δ f.val - C.invariant.integral δ f.val

end Langlands.Stabilization.Local.Twisted
