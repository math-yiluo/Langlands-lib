import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussAbsoluteExponent
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussDirichletSummability

/-! # Exponent, Hecke extension and absolute convergence of the rank-two Gauss sum series -/

set_option autoImplicit false

universe u

namespace Langlands.KazhdanPatterson

/-- In the setting of Kazhdan–Patterson §II.3, the quasicharacter `φ` has a unique absolute
exponent and a unique Hecke extension, and the Gauss sum series converges absolutely when the
exponent exceeds `3/2`. -/
theorem kpRankTwoGaussDirichletConvergence :
    KPRankTwoGaussDirichletConvergenceStatement.{u} := by
  intro K _ _ _ n _ hζ S _ htame φ
  refine ⟨KPRankTwoGaussHecke.existsUnique_hasAbsoluteExponent φ,
    KPRankTwoGaussHecke.existsUnique_isHeckeExtension φ, ?_⟩
  intro ε _ ψ hψ X hX T σ hσ h32
  exact KPRankTwoGaussSummability.summable_norm_kpGaussDirichletTerm hζ htame ε hψ X hX φ T hσ
    h32

end Langlands.KazhdanPatterson
