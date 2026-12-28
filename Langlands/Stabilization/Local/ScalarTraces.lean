import Langlands.Stabilization.Local.OrbitDetection

/-! # Splitting tempered twisted traces by the fixed split centre -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.ScalarTraces

open GroupScheme Endoscopy.SimultaneousTransfer Weighted WeightedPadic EpsilonBound PadicTraceBound
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe u

/-- Unitary models whose distributed character is a tempered twisted trace. -/
def spectrum {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (M : SourceSpace F) : Set (Unitary.{u} M) :=
  {π | ∃ τ : TemperedOmega.{u} M, π.trace.comp M.tests.classOf = τ.trace}

/-- The finite sum can have repetitions. The individual terms have scalar
unitary action of the fixed split component. -/
def Statement : Prop :=
  TemperedTraceStatement.{u,0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M → ∀ A : TwistedSplitComponent M.α,
    (∀ τ : TemperedOmega.{u} M, ∃ l : List (Unitary.{u} M),
      (∀ π ∈ l, π ∈ spectrum M ∧ ∃ χ, Acts A χ π) ∧
      τ.trace = (l.map (fun π => π.trace.comp M.tests.classOf)).sum) ∧
    OrbitDetection.ScalarSpan A (spectrum.{u} M)

end Langlands.Stabilization.Local.ScalarTraces
