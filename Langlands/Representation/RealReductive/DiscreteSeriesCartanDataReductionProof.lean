import Langlands.Representation.RealReductive.DiscreteSeriesCartanExpansionReductionStatement
import Langlands.Representation.RealReductive.DiscreteSeriesCompactCartanCharacterReductionProof
import Langlands.Representation.RealReductive.EllipticCartanZeroGroup

/-!
# Proof of `DiscreteSeriesCartanDataReductionStatement`

Harish-Chandra's parametrization of the discrete series of connected `⁰G` gives every discrete
series of `G` modulo `A_G` a regular parameter on the compact Cartan subalgebra `𝔥 ∩ ⁰𝔤` of
`⁰𝔤`, for a θ-stable Cartan subalgebra `𝔥` of split rank `0`, and the regular parameter selects
a positive system of the roots of `𝔥`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory
open RealReductiveGroup

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The parametrization gives the data of part (a′).** For `𝔱 = 𝔥 ∩ ⁰𝔤`, a compact Cartan
subalgebra of `⁰𝔤` (`isCompactCartan_comap`), `discreteSeriesCompactCartanCharacterReduction`
turns the parametrization into a regular parameter `λ₀` on `𝔱` of the restriction of `δ` to
`⁰G`; the roots `α` of `𝔥` with `⟨λ₀, α|_𝔱⟩ > 0` form the positive system `P₀`
(`exists_isCartanPositiveSystem_comap`). -/
theorem discreteSeriesCartanDataReduction (R : RealReductiveGroup 𝔸 G) :
    DiscreteSeriesCartanDataReductionStatement.{u, v, w} R := by
  intro hParam hconn hR R₀ 𝔥 h𝔥 P hP μ hμ hc δ χ hds
  obtain ⟨hirr, hdsμ, hχ, hact⟩ := hds
  obtain ⟨lam, μ₀, -, -, hpar, -⟩ :=
    discreteSeriesCompactCartanCharacterReduction 𝔸 G R hParam hR hc μ hμ
      (𝔥.comap (R.zeroLieInclusion hR)) (isCompactCartan_comap hR h𝔥) δ χ hirr hdsμ hχ hact
  obtain ⟨P₀, hP₀, hroots⟩ := exists_isCartanPositiveSystem_comap hR h𝔥 hP hpar.2.2.1
  exact ⟨𝔥.comap (R.zeroLieInclusion hR), lam, μ₀, hpar,
    fun X => ⟨R.comapZeroLieInclusion hR 𝔥 X, rfl⟩, P₀, hP₀, hroots⟩

end Langlands.RealReductive
