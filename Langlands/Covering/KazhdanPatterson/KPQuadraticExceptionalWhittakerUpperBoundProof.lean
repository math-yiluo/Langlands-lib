import Langlands.Covering.KazhdanPatterson.KPQuadraticTranspose
import Langlands.Covering.KazhdanPatterson.KPQuadraticGaussTranspose
import Langlands.Covering.KazhdanPatterson.KPQuadraticWhittakerReduction

namespace Langlands.KazhdanPatterson

universe u

set_option maxHeartbeats 1500000 in
/-- The upper bound of Kazhdan–Patterson, Corollary II.2.6(b), for the dyadic double cover of GL₂. -/
theorem kpQuadraticExceptionalWhittakerUpperBound :
    KPQuadraticExceptionalWhittakerUpperBoundStatement.{u} := by
  intro F _ _ _ _ _ _ hζ hn H hH c hc χ _ hA σ hσ
  refine kpQuadraticExceptionalWhittakerUpperBoundAtCover_of_transpose hn H c hA hσ ?_
  intro D ε P hP ψ g hg μF hμF hnull I hI _ _ _ μ _ _ _ _
  obtain ⟨M, hM, h⟩ := Quadratic.transpose_factor hn hζ H hH c hA hσ P hP ψ hg μF hμF hnull I hI μ
  exact (finrank_range_le_of_torusEvaluation_factor hn P (P.weylTwist hg)
    (kpWhittakerTranspose hn ψ I μ) M h).trans hM

end Langlands.KazhdanPatterson
