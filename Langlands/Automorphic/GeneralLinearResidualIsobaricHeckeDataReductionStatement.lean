import Langlands.Automorphic.GeneralLinearResidualIsobaricHeckeDataStatement
import Langlands.Automorphic.GeneralLinearResidualSpehHeckeDataStatement

/-! # Isobaric Hecke data of the residual spectrum of `GL_n` from its Speh form -/

universe uV

namespace Langlands.Automorphic.DiscreteHeckeIsolation

/-- The Speh form of the spherical Hecke data of a noncuspidal irreducible summand of
`L²([GL_{r+1}])` implies its isobaric form, at the same carrier universe `uV`: the constituents
are the determinant norm twists `σ ⊗ ‖det‖ ^ ((m + 1)/2 - j)`, `1 ≤ j ≤ m`. -/
def GeneralLinearResidualIsobaricHeckeDataReductionStatement : Prop :=
  GeneralLinearResidualSpehHeckeDataStatement.{uV} →
    GeneralLinearResidualIsobaricHeckeDataStatement.{uV}

end Langlands.Automorphic.DiscreteHeckeIsolation
