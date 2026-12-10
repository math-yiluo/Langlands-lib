import Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement
import Langlands.Representation.RealReductive.SplitRankOne

/-!
# Regularity of the invariant integral in split rank at most one

The restriction of `InvariantIntegralRegularityStatement` (S14.3 of the design note
`notes/representation/real-reductive-groups-design.md`) to linear real reductive groups whose
θ-stable Cartan subalgebras have split rank at most one (`HasSplitRankAtMostOne`).
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup
open scoped ContDiff ENNReal NNReal TensorProduct

universe u v

/-- **Regularity of the invariant integral in split rank at most one**: the statement
`InvariantIntegralRegularityStatement` (Wallach 1988, 7.4.6, printed p. 247, and 7.4.8–7.4.10,
printed pp. 248–250; Bouaziz 1994, §3.2, printed pp. 579–580, and §3.3, (*), printed p. 581)
with the one added hypothesis `R.HasSplitRankAtMostOne`: every θ-stable Cartan subalgebra of
`𝔤` has split rank at most one. The conclusions (a)–(c) are those of the general statement. -/
def InvariantIntegralRegularityRankOneStatement : Prop :=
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
      -- (a) absolute convergence at the regular points
      (∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
        ∀ x ∈ R.rhoCoverRegularSet 𝔥 P,
          Integrable (centralizingOrbitFunction (R.cartanSubgroup 𝔥)
            ((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) f) ν) ∧
      -- (a) a smooth extension to `H̃''`
      (∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
        ∃ E : R.rhoCover 𝔥 P → ℂ,
          R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverImaginaryRegularSet 𝔥 P) E ∧
            ∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = R.invariantIntegral 𝔥 P ν f x) ∧
      -- (a) Schwartz bounds: continuity of `f ↦ F_f` from `𝒞(⁰G)` to `𝒞(H̃'')`
      (∀ (word : List (R.cartanZeroLieAlgebra 𝔥)) (r : ℝ), 0 ≤ r →
        ∃ (C : ℝ≥0) (n : ℕ) (left right : Fin n → List R.zeroGroupLieAlgebra) (s : Fin n → ℝ),
          ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
            ∀ E : R.rhoCover 𝔥 P → ℂ,
              R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverImaginaryRegularSet 𝔥 P) E →
              (∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = R.invariantIntegral 𝔥 P ν f x) →
              R.rhoCoverSchwartzSeminorm 𝔥 P (R.rhoCoverImaginaryRegularSet 𝔥 P) word r E ≤
                (C : ℝ≥0∞) * ∑ i, schwartzDerivativeSeminorm d (left i) (right i) (s i) f) ∧
      -- (b) compact support
      (∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f → HasCompactSupport f →
        HasCompactSupport (R.invariantIntegral 𝔥 P ν f)) ∧
      -- (c) smoothness across the walls of the compact imaginary roots
      (∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
        ∃ E : R.rhoCover 𝔥 P → ℂ,
          R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverNoncompactRegularSet 𝔥 P) E ∧
            ∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = R.invariantIntegral 𝔥 P ν f x) ∧
      -- (c) the imaginary signature is trivial on `H`
      (∀ g : R.zeroGroup, g ∈ R.cartanSubgroup 𝔥 →
        ∀ P' : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsConjugatePositiveSystem 𝔥 g P P' →
          R.imaginarySignature 𝔥 P P' = 1) ∧
      -- (c) the normalizer of `H` and the imaginary signature
      (∀ g : R.zeroGroup, g ∈ Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup) →
        ∀ P' : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsConjugatePositiveSystem 𝔥 g P P' →
          (∀ Q Q' : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 Q →
            R.IsConjugatePositiveSystem 𝔥 g Q Q' →
              R.imaginarySignature 𝔥 Q Q' = R.imaginarySignature 𝔥 P P') ∧
          ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f → ∀ x : R.rhoCover 𝔥 P',
            R.rhoCoverExtend 𝔥 P (R.invariantIntegral 𝔥 P ν f)
                (g⁻¹ * ((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) * g,
                  (((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂˣ) : ℂ)) =
              R.invariantIntegral 𝔥 P' ν f x ∧
            R.invariantIntegral 𝔥 P' ν f x =
              R.imaginarySignature 𝔥 P P' *
                R.realComplexSign 𝔥 P P' (x : R.cartanSubgroup 𝔥 × ℂˣ).1 *
                R.rhoCoverExtend 𝔥 P (R.invariantIntegral 𝔥 P ν f)
                  (((R.rhoCoverTransfer 𝔥 P' P (x : R.cartanSubgroup 𝔥 × ℂˣ)).1 :
                      R.zeroGroup),
                    (((R.rhoCoverTransfer 𝔥 P' P (x : R.cartanSubgroup 𝔥 × ℂˣ)).2 : ℂˣ) : ℂ)))

end Langlands.RealReductive

end
