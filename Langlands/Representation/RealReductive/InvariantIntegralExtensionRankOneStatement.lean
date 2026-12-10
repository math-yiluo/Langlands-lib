import Langlands.Representation.RealReductive.InvariantIntegralExtensionStatement
import Langlands.Representation.RealReductive.SplitRankOne

/-!
# Smooth extension of the invariant integral in split rank at most one

The restriction of `InvariantIntegralExtensionStatement` (S14.4 of the design note
`notes/representation/real-reductive-groups-design.md`) to linear real reductive groups whose
θ-stable Cartan subalgebras have split rank at most one (`HasSplitRankAtMostOne`).
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup

universe u v

/-- **Smooth extension of the invariant integral in split rank at most one**: the statement
`InvariantIntegralExtensionStatement` (Knapp 1986, §XI.4, (11.36), printed p. 402, and §XI.6,
printed pp. 407–410; Bouaziz 1994, condition I3, printed p. 580, and Théorème 3.3.1, printed
p. 582; Shelstad 1979, p. 40) with the one added hypothesis `R.HasSplitRankAtMostOne`: every
θ-stable Cartan subalgebra of `𝔤` has split rank at most one. Hypothesis and conclusion are
otherwise those of the general statement. -/
def InvariantIntegralExtensionRankOneStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsConnectedRealPoints →
    R.HasSplitRankAtMostOne →
    ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
    ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P →
    ∀ (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
      (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
      (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))),
      IsCompatible (R.cartanSubgroup 𝔥) μ μH ν →
      ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
        (∀ 𝔥' : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥' →
          R.splitRank 𝔥 < R.splitRank 𝔥' →
          ∀ (μH' : Measure (R.cartanSubgroup 𝔥')) [μH'.IsHaarMeasure]
            [IsMulRightInvariant μH'] (ν' : Measure (LeftQuotient (R.cartanSubgroup 𝔥'))),
            IsCompatible (R.cartanSubgroup 𝔥') μ μH' ν' →
            ∀ h : R.cartanSubgroup 𝔥', R.weylDiscriminant ((h : R.zeroGroup) : G) ≠ 0 →
              cartanOrbitalIntegral 𝔥' ν' (h : R.zeroGroup) f = 0) →
        ∃ E : R.rhoCover 𝔥 P → ℂ,
          R.IsRhoCoverSmoothOn 𝔥 P Set.univ E ∧
          (∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = R.invariantIntegral 𝔥 P ν f x) ∧
          (∀ (word : List (R.cartanZeroLieAlgebra 𝔥)) (r : ℝ), 0 ≤ r →
            R.rhoCoverSchwartzSeminorm 𝔥 P Set.univ word r E < ⊤) ∧
          (HasCompactSupport f → HasCompactSupport E)

end Langlands.RealReductive

end
