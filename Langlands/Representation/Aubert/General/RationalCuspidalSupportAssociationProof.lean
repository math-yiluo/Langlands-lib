import Langlands.Representation.Aubert.General.RationalCuspidalSupportAssociationReduction
import Langlands.Representation.Aubert.General.RationalCuspidalJacquetFactorProof

/-! # Association of actual rational cuspidal support data: proof -/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- Renard, Théorème VI.5.4, (iv) ⇒ (i), on the actual standard rational-point
families: if an irreducible smooth complex representation is an actual
subquotient of the normalized inductions of two irreducible inside-Levi cuspidal
data `(I, σ)` and `(I', σ')`, one rational point `n` satisfies
`rootAssociation i ν hN hZ I I' n`, conjugates `levi i ν I'` into `levi i ν I`
by the membership equivalence `hn`, and gives an isomorphism
`σ' ≅ (conjugationFunctor n hn).obj σ`. The reduction of this statement to
cuspidal Jacquet-factor extraction is applied to the proof of that
extraction. -/
theorem rationalCuspidalSupportAssociation :
    RationalCuspidalSupportAssociationStatement.{u, v} :=
  rationalCuspidalSupportAssociation_of_cuspidalJacquetFactorExtraction
    rationalCuspidalJacquetFactorExtraction

end Langlands.Aubert.General.RationalPointFamily
