import Langlands.Covering.KazhdanPatterson.KPEisensteinAbsoluteConvergenceProof
import Langlands.Covering.KazhdanPatterson.KPEisensteinBorelInvarianceProof
import Langlands.Covering.KazhdanPatterson.KPEisensteinCenterFinite
import Langlands.Covering.KazhdanPatterson.KPEisensteinSeriesBasicProperties

/-! # Convergence and automorphy of the Kazhdan–Patterson Eisenstein series -/

set_option autoImplicit false

universe u w

namespace Langlands.KazhdanPatterson

/-- In the strict convergence chamber, the Eisenstein series of an inducing
section is a smooth genuine metaplectic form. -/
theorem kpEisensteinSmoothAutomorphy : KPEisensteinSmoothAutomorphy.{u, w} := by
  intro K _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hω hl hdom f hf
  let := D.adelicTopology
  have hmajor := kpEisensteinAbsoluteConvergence K n r A D c hOpen hπ hA σ hσ ε ω l
    hω hl hdom f hf
  exact ⟨kpEisensteinSeries_continuous D σ c hOpen hπ hA hσ hf hmajor,
    kpEisensteinSeries_isGenuine D σ (kpEisensteinSection_isGenuine D σ c hOpen hπ hA hσ hω hf),
    kpEisensteinSeries_isRationalInvariant D σ c hOpen hπ hA hσ hf,
    kpEisensteinSeries_hasFiniteLevel D σ c hOpen hπ hA hσ hf,
    (kpEisensteinSeries_hasDifferentialLaw D σ c hOpen hπ hA hσ hω hl hdom hf).1,
    kpEisensteinSeries_isCenterFinite D σ c hOpen hπ hA hσ ω hω hl hdom hf,
    kpEisensteinSeries_hasUniformModerateGrowth D σ c hOpen hπ hA hσ hω hl hdom hf⟩

/-- The Kazhdan–Patterson Eisenstein construction is independent of the rational
Borel coset representatives, converges absolutely and uniformly on compact
sets, and produces a smooth genuine metaplectic form in the strict chamber. -/
theorem kpEisensteinConvergence : KPEisensteinConvergenceStatement.{u, w} :=
  ⟨kpEisensteinSectionsBorelInvariance, kpEisensteinAbsoluteConvergence,
    kpEisensteinSmoothAutomorphy⟩

end Langlands.KazhdanPatterson
