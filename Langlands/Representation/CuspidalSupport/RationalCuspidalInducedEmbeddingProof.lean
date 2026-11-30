import Langlands.Representation.CuspidalSupport.RationalCuspidalInducedEmbeddingFromWhole
import Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionProof

/-!
# Renard VI.7.2: every smooth representation embeds in a finite sum of induced cuspidals

For every connected reductive group over a nonarchimedean local field, with an
actual maximal split torus, a generic cocharacter and the published structural
premises, every smooth complex representation of the rational points embeds by
an injective intertwining map into the actual finite direct sum of the actual
normalized inductions of cuspidal representations of the standard Levis.

The proof applies the published reduction
`rationalCuspidalInducedEmbedding_of_wholeStatement` to the published proof
`Langlands.CuspidalSupport.rationalWholeCuspidalCategoryDecomposition` of the
first decomposition of Renard VI.3.5.
-/

namespace Langlands.Aubert.General.RationalPointFamily

universe u v

/-- Renard VI.7.2, consequence of the injectivity of the I/R unit: on the actual
standard rational-point family, every smooth complex representation with carrier
in `Type v` embeds equivariantly into the actual finite direct sum over the
standard indices of normalized inductions of cuspidal representations of the
standard Levis, with carriers in `Type (max u v)`. The field and group universe
`u` and the carrier universe `v` are independent. -/
theorem rationalCuspidalInducedEmbedding :
    RationalCuspidalInducedEmbeddingStatement.{u, v} :=
  rationalCuspidalInducedEmbedding_of_wholeStatement
    CuspidalSupport.rationalWholeCuspidalCategoryDecomposition.{u, v}

end Langlands.Aubert.General.RationalPointFamily
