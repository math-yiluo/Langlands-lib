import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCartanNumeratorReductionStatement

/-!
# Proof of the reduction of part (a″) to the character formula of a limit

`limitOfDiscreteSeriesCartanNumeratorReduction` proves
`LimitOfDiscreteSeriesCartanNumeratorReductionStatement R`, and
`limitOfDiscreteSeriesCartanNumeratorRankOneReduction` proves its form for split rank at most one,
`LimitOfDiscreteSeriesCartanNumeratorRankOneReductionStatement R`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory
open RealReductiveGroup

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The identity component of a topological group is a connected space. -/
theorem connectedSpace_connectedComponentOfOne (H : Type*) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] : ConnectedSpace (Subgroup.connectedComponentOfOne H) :=
  Subtype.connectedSpace (isConnected_connectedComponent (x := (1 : H)))

/-- `LimitOfDiscreteSeriesCartanNumeratorReductionStatement R`: the regular character function
`Θ` of `δ`, read on the identity component `G'` of `⁰G`, is a regular character function of the
restriction of `δ` to `G'` (`IdentityComponentRegularCharacterTransferStatement`); `G'` is
connected, so the character formula of the limits
(`LimitOfDiscreteSeriesCompactCartanCharacterStatement` for `G'`) gives
`IsCompactCartanCharacterFormula 𝔱 λ₀ Δ` for it; and
`LimitOfDiscreteSeriesNumeratorTranscriptionStatement R` reads this formula on the ρ-cover. -/
theorem limitOfDiscreteSeriesCartanNumeratorReduction (R : RealReductiveGroup 𝔸 G) :
    LimitOfDiscreteSeriesCartanNumeratorReductionStatement.{u, v, w} R := by
  intro hST hTr hTx hconn hR R₀ 𝔥 h𝔥 P hP μ hμ hconn₀ δ χ Θ hadm hΘ 𝔱 lam₀ Δ hlim h𝔱 P₀ hP₀
    hΔ
  -- in both cases `A_G` acts on `δ` by `χ⁻¹` for a continuous `χ`
  have hχ : Continuous χ ∧
      ∀ (a : R.splitComponent) (x : δ.Space), δ.action (a : G) x = (↑((χ a)⁻¹) : ℂ) • x := by
    rcases hadm with h | h
    · exact ⟨h.2.2.1, h.2.2.2⟩
    · exact ⟨h.1, h.2.1⟩
  obtain ⟨μ', χ', hμ', hΘ'⟩ := hTr hconn μ hμ hconn₀ δ χ Θ hχ.1 hχ.2 hΘ
  have hform := hST hconn (connectedSpace_connectedComponentOfOne R.zeroGroup) 𝔱 lam₀ Δ _
    hlim μ' χ' _ hμ' hΘ'
  exact hTx hconn 𝔥 h𝔥 P hP hconn₀ Θ 𝔱 lam₀ Δ hlim.1 hlim.2.2.1 hform h𝔱 P₀ hP₀ hΔ

/-- `LimitOfDiscreteSeriesCartanNumeratorRankOneReductionStatement R`: for `R` of split rank at
most one, `LimitOfDiscreteSeriesCompactCartanCharacterRankOneStatement R` supplies the
hypothesis of `limitOfDiscreteSeriesCartanNumeratorReduction`. -/
theorem limitOfDiscreteSeriesCartanNumeratorRankOneReduction (R : RealReductiveGroup 𝔸 G) :
    LimitOfDiscreteSeriesCartanNumeratorRankOneReductionStatement.{u, v, w} R :=
  fun hST hTr hTx hrank =>
    limitOfDiscreteSeriesCartanNumeratorReduction R (hST hrank) hTr hTx

end Langlands.RealReductive
