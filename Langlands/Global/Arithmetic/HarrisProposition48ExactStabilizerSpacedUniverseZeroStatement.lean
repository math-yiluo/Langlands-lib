import Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement

/-! # Spaced exact-stabilizer form of Proposition 4.8 for number fields in `Type` -/

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

/-- The spaced exact-stabilizer proposition with `E`, `E'` and `L` in `Type`.
The local field and the spectral presentations have independent universes. -/
abbrev Proposition48ExactStabilizerSpacedUniverseZeroStatement : Prop :=
  Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV}

end Langlands.Global.Harris
