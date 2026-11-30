import Langlands.Automorphic.GeneralLinearL2SphericalHeckeCharacterStatement
import Langlands.Automorphic.GeneralLinearResidualSpehConstituentStatement
import Langlands.Automorphic.GeneralLinearResidualSpehHeckeDataStatement

/-! # Spherical Hecke data of the residual spectrum of `GL_n` from its local constituents

The spherical Hecke character of an irreducible summand of `L²([GL_{r+1}])`, together with the
residual spectrum theorem of Mœglin and Waldspurger at the unramified places, gives the spherical
Hecke data of the Speh representations. The module states the implication and contains no
proof. -/

universe uV

namespace Langlands.Automorphic.DiscreteHeckeIsolation

/-- The spherical Hecke character of irreducible summands of `L²([GL_{r+1}])`
(`GeneralLinearL2SphericalHeckeCharacterStatement`) and the local constituents of the residual
spectrum at the unramified places (`GeneralLinearResidualSpehConstituentStatement.{uV}`) imply
the spherical Hecke data of the Speh representations in the residual spectrum
(`GeneralLinearResidualSpehHeckeDataStatement.{uV}`), at the same carrier universe `uV`. -/
def GeneralLinearResidualSpehHeckeDataReductionStatement : Prop :=
  GeneralLinearL2SphericalHeckeCharacterStatement →
    GeneralLinearResidualSpehConstituentStatement.{uV} →
      GeneralLinearResidualSpehHeckeDataStatement.{uV}

end Langlands.Automorphic.DiscreteHeckeIsolation
