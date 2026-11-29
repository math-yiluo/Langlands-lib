import Langlands.Representation.Exponents.LeviCompletionEquivarianceStatement
import Langlands.Representation.Exponents.LeviJacquetContragredientStatement

/-! # Contragredient reciprocity from the opposite Jacquet completion comparison -/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

/-- The Levi-equivariant, natural completion comparison of Renard VI.9.7 implies
the natural isomorphism of normalized Jacquet functors with smooth contragredients. -/
def LeviCompletionContragredientStatement : Prop :=
  LeviCompletionEquivarianceStatement.{u, v} →
    LeviCompletionOppositeJacquetStatement.{u, v} →
      LeviJacquetContragredientStatement.{u, v}

end Langlands.Aubert.General.RepresentedParabolic
