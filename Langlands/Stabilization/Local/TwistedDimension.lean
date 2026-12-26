import Langlands.Stabilization.Local.TwistedSupport

/-! # The dimension of the twisted local test quotient -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe z

/-- At an invariant parameter the dimension is bounded by the size of
any finite family meeting every rational orbit of the entire fibre. -/
def TwistedDimensionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {Y : Type z} [TopologicalSpace Y] [T2Space Y] (A : Coordinates M Y) (y : Y),
    let Q := LocalTests M.tests (regularNear M.tests A.index {y})
    FiniteDimensional ℂ Q ∧
      ∀ R : Set (rationalPoints M.G), R.Finite →
        (∀ x, A.P.value x = y → ∃ r ∈ R, (rationalTwist M.α).IsConjugate ⊤ r x) →
          Module.finrank ℂ Q ≤ R.ncard

end Langlands.Stabilization.Local.Twisted
