import Langlands.BaseChange.Unitary.SimilitudeGlobalTests

/-! # The global similitude tests implication -/

set_option autoImplicit false

open NumberField _root_.Algebra

namespace Langlands.BaseChange.Unitary

/-- The stabilizing local bump property implies the global tests theorem. -/
def SimilitudeGlobalTestsOfStabilizingBumps
    {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
    [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
    [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
    [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
    {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l) : Prop :=
  SimilitudeStabilizingBumps D → SimilitudeStableBaseChangeGlobalTests D

end Langlands.BaseChange.Unitary
