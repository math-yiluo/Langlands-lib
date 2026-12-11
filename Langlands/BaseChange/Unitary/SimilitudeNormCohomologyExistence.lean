import Langlands.BaseChange.Unitary.SimilitudeRationalClasses

/-! # Localization and the quadratic obstruction in norm coordinates -/

set_option autoImplicit false

open NumberField

namespace Langlands.BaseChange.Unitary

/-- In a quadratic compositum, the localization kernel is finite and the
obstruction quotient and its upper kernel have the asserted orders. -/
def SimilitudeNormCohomologyExistence : Prop :=
  ∀ (k K P M : Type) [Field k] [NumberField k] [Field K] [NumberField K]
    [Field P] [NumberField P] [Field M] [NumberField M]
    [Algebra k K] [Algebra K P] [Algebra k M] [Algebra k P] [Algebra M P]
    [IsScalarTower k K P] [IsScalarTower k M P] [Algebra.IsPushout k M K P]
    [Algebra.IsQuadraticExtension k M] [Algebra.IsQuadraticExtension K P]
    [FiniteDimensional K P] (n l : ℕ),
    Module.finrank k K = n → Nonempty (SimilitudeNormCohomologyMaps k K P M n l)

end Langlands.BaseChange.Unitary
