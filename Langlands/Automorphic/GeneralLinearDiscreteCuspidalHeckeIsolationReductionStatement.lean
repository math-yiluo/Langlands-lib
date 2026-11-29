import Langlands.Automorphic.GeneralLinearResidualIsobaricHeckeDataStatement
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityStatement

/-! # Reduction of discrete Hecke isolation for `GL_n` -/

universe uV

namespace Langlands.Automorphic.DiscreteHeckeIsolation

/-- The residual isobaric Hecke data and cuspidal Euler constituent recovery imply Hecke
isolation of a cuspidal realization in the canonical discrete spectrum of `GL_n`. -/
def GeneralLinearDiscreteCuspidalHeckeIsolationReductionStatement : Prop :=
  GeneralLinearResidualIsobaricHeckeDataStatement.{uV} →
    Unramified.CuspidalEulerConstituentRecoveryStatement.{0, uV} →
      GeneralLinearDiscreteCuspidalHeckeIsolationStatement

end Langlands.Automorphic.DiscreteHeckeIsolation
