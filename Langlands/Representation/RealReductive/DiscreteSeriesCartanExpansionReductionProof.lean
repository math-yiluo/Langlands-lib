import Langlands.Representation.RealReductive.DiscreteSeriesCartanExpansionReductionStatement

/-!
# Proof of `DiscreteSeriesCartanExpansionReductionStatement`

Part (a) of `DiscreteSeriesCartanCharacterStatement` follows from parts (a′) and (a″), the
existence of the data they need, and part (a) for disconnected `⁰G`, by a case distinction on
the connectedness of `⁰G` and on the kind of the representation.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory
open RealReductiveGroup

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Part (a) from its connected and disconnected cases.** For disconnected `⁰G` the
expansion is the hypothesis `DiscreteSeriesCartanExpansionDisconnectedStatement`. For connected
`⁰G`, a discrete series receives the data of part (a′) from `DiscreteSeriesCartanDataStatement`
and a nondegenerate limit the data of part (a″) from
`LimitOfDiscreteSeriesCartanDataStatement`; the signed numerator they produce
(`HasSignedCartanNumerator`) is an expansion with constant `(−1)^q ε_I(P₀, P)`. -/
theorem discreteSeriesCartanExpansionReduction (R : RealReductiveGroup 𝔸 G) :
    DiscreteSeriesCartanExpansionReductionStatement.{u, v, w} R := by
  intro hA' hA'' hDS hL hD hconn hR 𝔥 h𝔥 P hP μ hμ δ χ Θ hδ hΘ
  by_cases hc : ConnectedSpace R.zeroGroup
  · rcases hδ with hds | hlim
    · obtain ⟨𝔱, lam₀, μ₀, hpar, hsub, P₀, hP₀, hroots⟩ := hDS hconn 𝔥 h𝔥 P hP μ hμ hc δ χ hds
      obtain ⟨-, -, hχ, hact⟩ := hds
      obtain ⟨lam, -, η, hη, -, hexp⟩ :=
        hA' hconn 𝔥 h𝔥 P hP μ hμ hc δ χ Θ hχ hact hΘ 𝔱 lam₀ μ₀ hpar hsub P₀ hP₀ hroots
      exact ⟨η, _, hη, hexp⟩
    · obtain ⟨𝔱, lam₀, Δ, hlds, hsub, P₀, hP₀, hroots⟩ := hL hconn 𝔥 h𝔥 P hP hc δ χ hlim
      obtain ⟨lam, -, η, hη, -, hexp⟩ :=
        hA'' hconn 𝔥 h𝔥 P hP μ hμ hc δ χ Θ (Or.inr hlim) hΘ 𝔱 lam₀ Δ hlds hsub P₀ hP₀ hroots
      exact ⟨η, _, hη, hexp⟩
  · exact hD hconn 𝔥 h𝔥 P hP μ hμ hc δ χ Θ hδ hΘ

end Langlands.RealReductive
