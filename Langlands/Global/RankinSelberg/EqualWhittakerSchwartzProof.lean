import Langlands.Global.RankinSelberg.EqualGaugeSpecialization
import Langlands.Global.RankinSelberg.WhittakerSchwartzGauge

/-! # The Whittaker–Schwartz bound for every actual cuspidal realization -/

universe u
set_option autoImplicit false

namespace Langlands.Global.RankinSelbergGlobal

/-- The weighted Whittaker–Schwartz integral of every actual cuspidal
realization is finite above one nonnegative threshold, uniform in the standard
character, the vector and the Schwartz–Bruhat function. -/
theorem equalWhittakerSchwartz : EqualWhittakerSchwartzStatement.{u} :=
  equalGaugeSpecialization whittakerSchwartzGauge

end Langlands.Global.RankinSelbergGlobal
