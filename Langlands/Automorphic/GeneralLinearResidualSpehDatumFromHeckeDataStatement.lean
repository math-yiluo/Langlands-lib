import Langlands.Automorphic.GeneralLinearResidualSpehDatumStatement
import Langlands.Automorphic.GeneralLinearResidualSpehHeckeDataStatement

/-! # Recovering the residual Speh datum from spherical Hecke data -/

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

/-- The spherical Speh Hecke data suffice to recover the multiset of cuspidal
classes of any finite-place datum of the realized summand. -/
def GeneralLinearResidualSpehDatumFromHeckeDataStatement : Prop :=
  GeneralLinearResidualSpehHeckeDataStatement.{0} → GeneralLinearResidualSpehDatumStatement

end Langlands.Automorphic.DiscreteHeckeIsolation
