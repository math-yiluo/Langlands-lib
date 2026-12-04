import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisIsometry
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisSurjectivity
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceCharacterInversion
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalFixedCoefficientFiniteness
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearSourcePlancherelRealization

/-! # Assembly of the source Plancherel theorems -/

universe u uV

namespace Langlands.HarishChandraSchwartz

/-- The source isometry, inversion and finiteness statements, together with the
universal statement and actual realization at the integral compact of `GL_n`. -/
def RationalSourcePlancherelStatement : Prop :=
  RationalSourceSynthesisIsometryStatement.{u, uV} ∧
    RationalSourceSynthesisInverseStatement.{u, uV} ∧
    RationalSourceSynthesisSurjectivityStatement.{u, uV} ∧
    RationalSourceCharacterInversionStatement.{u, uV} ∧
    RationalFixedCoefficientFinitenessStatement.{u, uV} ∧
    RationalDiscreteSeriesOrbitFinitenessStatement.{u, uV} ∧
    GeneralLinearSourcePlancherelStatement.{u, uV} ∧
    GeneralLinearSourcePlancherelRealizationStatement.{u, uV}

/-- The assembly from component continuity and the inverse on the image. -/
def RationalSourcePlancherelReductionStatement : Prop :=
  RationalSourceComponentContinuityStatement.{u, uV} →
    RationalSourceSynthesisInverseStatement.{u, uV} →
    RationalSourcePlancherelStatement.{u, uV}

end Langlands.HarishChandraSchwartz
