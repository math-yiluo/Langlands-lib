import Langlands.Group.GL.UpperBruhatStatement
import Langlands.GroupScheme.Rational.Statement

/-! # Recovery of upper triangular Bruhat factorization for `GL_N` -/

universe u

namespace Langlands.BruhatTits.Bruhat

/-- The rational Bruhat decomposition for connected reductive groups
implies the concrete upper triangular factorization for invertible
matrices over a field. -/
def GeneralLinearUpperBruhatRecoveryStatement : Prop :=
  GroupScheme.RationalBruhatStatement.{u} →
    GeneralLinear.FieldUpperBruhatFactorizationTheorem.{u}

end Langlands.BruhatTits.Bruhat
