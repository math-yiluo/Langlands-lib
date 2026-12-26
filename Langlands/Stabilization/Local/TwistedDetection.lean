import Langlands.Stabilization.Local.TwistedDimension

/-! # Common regular detection and finite interpolation on one twisted fibre -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe z

/-- The ordinary Shalika projections of a single finite set of arbitrarily
near common regular points span the geometric distributions of the fibre.
The number of points equals the dimension of the local test quotient. -/
def TwistedDetectionStatement : Prop :=
  TwistedDimensionStatement.{z} → TwistedSupportStatement.{z} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} (L : SourceLevi X M)
    {Y : Type z} [TopologicalSpace Y] [ZeroDimensionalSpace Y] [T2Space Y] (A : Coordinates M Y),
    (∀ U : Set Y, IsOpen U → ∀ f : M.tests.Q,
      (∀ i ∈ L.L.regular, A.index i ∈ U → M.tests.eval i f = 0) →
      ∀ i, A.index i ∈ U → M.tests.eval i f = 0) ∧
    (∀ C : Set Y, Detects M.tests (regularNear M.tests A.index C) L.L.regular) ∧
    ∀ y : Y, ∀ S ∈ nearClasses M.tests A.index {y},
      ∀ W ∈ regularNear M.tests A.index {y},
      ∃ P : Set (Regular M.α), P.Finite ∧ P ⊆ W ∩ L.L.regular ∧
        P.ncard = Module.finrank ℂ (LocalTests M.tests (regularNear M.tests A.index {y})) ∧
        (regularSpan M.tests P : Set (Dist M.tests)) ⊆ S ∧
        (regularSpan M.tests P).map (shalikaProjection M.tests A.index {y}) =
          sourceOver M (semisimpleFibre (M := M) A.P y)

end Langlands.Stabilization.Local.Twisted
