import Langlands.Representation.Aubert.General.RationalAubertOppositeInductionSelfAdjoint
import Langlands.Representation.Aubert.General.RationalAubertFunctorJacquetProof

/-! # The connected Aubert functor and opposite parabolic induction -/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- AGIKMS Theorem B.2.3(5): on finite-length representations, the connected Aubert
functor carries normalized parabolic induction from the standard parabolic `P_K` to
normalized induction from the opposite parabolic, followed by the Aubert functor of
the Levi factor. -/
theorem rationalAubertOppositeInduction : RationalAubertOppositeInductionStatement.{u, v} :=
  rationalAubertOppositeInductionStatement_of_jacquet rationalAubertFunctorJacquet

end Langlands.Aubert.General.RationalPointFamily
