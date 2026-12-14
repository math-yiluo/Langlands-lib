import Langlands.Representation.RealReductive.TemperedDiscreteSeriesEmbeddingReduction
import Langlands.Representation.RealReductive.DiscreteCoefficientCuspidality
import Langlands.Representation.RealReductive.CuspidalVanishing

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- Langlands, Lemma 4.10. An irreducible unitary tempered representation embeds
isometrically in normalized induction from a discrete series with imaginary parameter. -/
theorem temperedDiscreteSeriesEmbedding :
    TemperedDiscreteSeriesEmbeddingStatement.{u, v, w} := by
  apply temperedDiscreteSeriesEmbeddingReduction
  intro 𝔸 _ _ _ _ _ M _ _ _ S hS
  exact Or.inr ⟨discreteCoefficientCuspidality (S.zeroReductive hS),
    cuspidalVanishing (S.zeroReductive hS)⟩

end Langlands.RealReductive
