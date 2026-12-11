import Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement
import Langlands.Representation.RealReductive.CompactCartan

/-!
# Harish-Chandra's invariant integral on a compact Cartan subgroup

Harish-Chandra's regularity theorem for the invariant integral `F_f^T` of a Schwartz function
`f ∈ 𝒞(⁰G)` on a compact θ-stable Cartan subgroup `T` of `⁰G` (Wallach 1988, Theorem 7.4.6,
printed p. 247), with the smooth extension of `F_f^T` across the walls of the compact roots
(Bouaziz 1994, condition I2, for compactly supported `f`). The compact Cartan subgroups are
those of the elliptic Cartan subalgebras (`IsEllipticCartan`: θ-stable of split rank `0`).
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup
open scoped ContDiff ENNReal NNReal TensorProduct

universe u v

/-- **Harish-Chandra's invariant integral on a compact Cartan subgroup** (Wallach 1988,
Theorem 7.4.6, printed p. 247, with 7.4.5, printed p. 246, for `F_f^T` and 7.A.4.2 for the
space `B(T')`; Bouaziz 1994, §3.2, condition I2, printed p. 579, which holds for the orbital
integrals of compactly supported functions, printed p. 580; Wallach 1988, 7.1.1, Theorem (1),
printed p. 227, for the density of `C_c^∞` in the Schwartz space). Let `R` have connected real points, `𝔥` an elliptic Cartan
subalgebra (θ-stable of split rank `0`), so that its Cartan subgroup `T = R.cartanSubgroup 𝔥`
of `⁰G` is compact, `P` a positive system, `ν` a measure on `T\⁰G` compatible with Haar
measures on `⁰G` and `T`, and `F_f = R.invariantIntegral 𝔥 P ν f` for `f` in the Schwartz
space `𝒞(⁰G)`:

(i) `F_f` is smooth on the regular set `T̃'` of the ρ-cover (`rhoCoverRegularSet`), in the
form: some function `E` on `T̃` is smooth on `T̃'` and agrees with `F_f` there;

(ii) for every derivative word and weight `r ≥ 0` one finite sum of Schwartz seminorms of `f`
bounds the weighted seminorm `sup_{T̃'} (1 + σ)^r |∂(u) E|` of every such `E`: the
continuity of `f ↦ F_f` from `𝒞(⁰G)` to `B(T')`;

(iii) `F_f` extends smoothly across the walls of the compact roots, to the set `T̃_{In-reg}`
where no noncompact imaginary root character is trivial (`rhoCoverNoncompactRegularSet`). -/
def CompactCartanInvariantIntegralStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsConnectedRealPoints →
    ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsEllipticCartan 𝔥 →
    ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P →
    ∀ (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
      (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
      (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))),
      IsCompatible (R.cartanSubgroup 𝔥) μ μH ν →
      -- (i) smoothness on the regular set
      (∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
        ∃ E : R.rhoCover 𝔥 P → ℂ,
          R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverRegularSet 𝔥 P) E ∧
            ∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = R.invariantIntegral 𝔥 P ν f x) ∧
      -- (ii) continuity of `f ↦ F_f` from `𝒞(⁰G)` to `B(T')`
      (∀ (word : List (R.cartanZeroLieAlgebra 𝔥)) (r : ℝ), 0 ≤ r →
        ∃ (C : ℝ≥0) (n : ℕ) (left right : Fin n → List R.zeroGroupLieAlgebra) (s : Fin n → ℝ),
          ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
            ∀ E : R.rhoCover 𝔥 P → ℂ,
              R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverRegularSet 𝔥 P) E →
              (∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = R.invariantIntegral 𝔥 P ν f x) →
              R.rhoCoverSchwartzSeminorm 𝔥 P (R.rhoCoverRegularSet 𝔥 P) word r E ≤
                (C : ℝ≥0∞) * ∑ i, schwartzDerivativeSeminorm d (left i) (right i) (s i) f) ∧
      -- (iii) smooth extension across the walls of the compact roots
      (∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
        ∃ E : R.rhoCover 𝔥 P → ℂ,
          R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverNoncompactRegularSet 𝔥 P) E ∧
            ∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = R.invariantIntegral 𝔥 P ν f x)

end Langlands.RealReductive

end
