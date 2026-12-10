import Langlands.Representation.RealReductive.ZeroGroupNumeratorTranscription
import Langlands.Representation.RealReductive.ZeroReductiveRegularCharacter

/-!
# Part (a′) of `DiscreteSeriesCartanCharacterStatement` from the structure of elliptic Cartan
subgroups

This file proves `DiscreteSeriesCartanParameterNumeratorReductionStatement R`: the statements
`EllipticCartanSubgroupExpStatement R`, `EllipticCartanWeylSignStatement R` and
`CartanRootSpaceFinrankStatement R` imply `DiscreteSeriesCartanParameterNumeratorStatement R`.

The restriction of `δ` to `⁰G` is a discrete series of parameter `λ₀` for the real reductive
structure `R₀ = R.zeroReductive` on `⁰G`. By definition it has a regular character function `Θ₀`
on `⁰G` that satisfies Harish-Chandra's formula on the compact Cartan subgroup of `𝔱`. At regular
elements `Θ₀` agrees with the regular character function `Θ` of `δ`
(`eq_of_isRegularCharacterFunction_zeroReductive`), and the formula evaluates its characters only
at regular elements, so `Θ` satisfies the same formula. Then `zeroGroupNumeratorTranscription`
gives the signed numerator of `Θ` on the ρ-cover.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory RealReductiveGroup

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Part (a′) of `DiscreteSeriesCartanCharacterStatement` from the structure of elliptic Cartan
subgroups**: `EllipticCartanSubgroupExpStatement R`, `EllipticCartanWeylSignStatement R` and
`CartanRootSpaceFinrankStatement R` imply `DiscreteSeriesCartanParameterNumeratorStatement R`. -/
theorem discreteSeriesCartanParameterNumeratorReduction (R : RealReductiveGroup 𝔸 G) :
    DiscreteSeriesCartanParameterNumeratorReductionStatement.{u, v, w} R := by
  intro hI1 hI2 hI3 hconn hR R₀ 𝔥 h𝔥 P hP μ hμ hcon δ χ Θ hχc _ hΘ 𝔱 lam₀ μ₀ hds h𝔱𝔥 P₀ hP₀
    hP₀lam
  obtain ⟨h𝔱c, -, -, hμ₀, -, -, η, Θ₀, hΘ₀, ξ, d, ζ, hξc, hξd, hζ, hfor⟩ := hds
  have hform : R₀.IsCompactCartanCharacterFormula 𝔱 lam₀ (R₀.positiveRootsOfForm 𝔱 lam₀)
      (fun g => Θ (g : R.zeroGroup)) := by
    refine ⟨ξ, d, ζ, hξc, hξd, hζ, fun g hg hreg => ?_⟩
    have hA := eq_of_isRegularCharacterFunction_zeroReductive R hR
      (Units.continuous_val.comp hχc) hΘ hΘ₀ (g := (g : R.zeroGroup))
      ((R.isRegular_zeroReductive_iff hR _).1 hreg)
    show Θ (g : R.zeroGroup) * _ = _
    rw [hA]
    exact hfor g hg hreg
  exact zeroGroupNumeratorTranscription R hI1 hI2 hI3 hconn 𝔥 h𝔥 P hP hcon Θ 𝔱 lam₀ _ h𝔱c
    hform h𝔱𝔥 P₀ hP₀ hP₀lam

end Langlands.RealReductive
