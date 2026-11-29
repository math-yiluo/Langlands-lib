import Langlands.Representation.Exponents.LeviCompletionEquivarianceStatement
import Langlands.Representation.Exponents.LeviSecondAdjointnessStatement

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

def LeviCompletionSecondAdjointnessStatement : Prop :=
  LeviCompletionEquivarianceStatement.{u, max u v} →
    LeviCompletionOppositeJacquetStatement.{u, max u v} →
      LeviSecondAdjointnessStatement.{u, v}

end Langlands.Aubert.General.RepresentedParabolic
