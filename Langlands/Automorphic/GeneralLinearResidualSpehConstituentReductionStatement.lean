import Langlands.Automorphic.GeneralLinearResidualSpehCuspidalSupportStatement

/-! # The local constituents of the residual spectrum of `GL_n` from its cuspidal support

The realization of irreducible summands of `L²([GL_{r+1}])` by automorphic forms, together with
the cuspidal support of the noncuspidal ones at the finite places, gives the local constituents
of the residual spectrum at the unramified places. The module states the implication and
contains no proof. -/

universe uV

namespace Langlands.Automorphic.DiscreteHeckeIsolation

/-- The realization of irreducible summands of canonical `L²([GL_{r+1}])` by automorphic forms
(`GeneralLinearCanonicalSummandRealizationStatement`) and the cuspidal support of the noncuspidal
ones at the finite places (`GeneralLinearResidualSpehCuspidalSupportStatement.{uV}`) imply the
local constituents of the residual spectrum at the unramified places
(`GeneralLinearResidualSpehConstituentStatement.{uV}`), at the same carrier universe `uV`. -/
def GeneralLinearResidualSpehConstituentReductionStatement : Prop :=
  GeneralLinearCanonicalSummandRealizationStatement →
    GeneralLinearResidualSpehCuspidalSupportStatement.{uV} →
      GeneralLinearResidualSpehConstituentStatement.{uV}

end Langlands.Automorphic.DiscreteHeckeIsolation
