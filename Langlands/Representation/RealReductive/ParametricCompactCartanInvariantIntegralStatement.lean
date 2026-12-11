import Langlands.Representation.RealReductive.CompactCartanInvariantIntegralStatement

/-!
# The invariant integral of a smooth family on a compact Cartan subgroup

The parametric form of Harish-Chandra's regularity theorem for the invariant integral on a compact
Cartan subgroup `T` of `⁰G` (Wallach 1988, Theorem 7.4.6, printed p. 247, used for the families
`u_Y` of 7.4.10, printed pp. 249–250): for a family `a ↦ u_a` of Schwartz functions on `⁰G`,
smooth in `(a, g)`, whose derivatives in `a` are Schwartz functions with seminorms bounded locally
uniformly in `a`, the invariant integrals `F_{u_a}` form a function of `(x, a)` that is jointly
smooth on `T̃' × V`, obeys the seminorm bounds of Theorem 7.4.6 in every derivative in `a`, and
extends jointly smoothly across the walls of the compact roots. For a constant family this is
`CompactCartanInvariantIntegralStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup
open scoped ContDiff ENNReal NNReal TensorProduct Topology

universe u v

/-- **Harish-Chandra's invariant integral of a smooth family on a compact Cartan subgroup**
(Wallach 1988, Theorem 7.4.6, printed p. 247, applied to the families `u_Y` of 7.4.10, printed
pp. 249–250; Bouaziz 1994, §3.2, condition I2, printed pp. 579–580). Let `R` have connected real
points, `𝔥` an elliptic Cartan subalgebra with compact Cartan subgroup `T`, `P` a positive system
and `ν` a measure on `T\⁰G` compatible with Haar measures. A *family* is a function
`u : V → ⁰G → ℂ` on a finite-dimensional real normed space `V` such that

* `(X, a) ↦ u_a(g exp X)` is smooth at `(0, a)` for every `g ∈ ⁰G` and `a ∈ V`;
* for all `k`, `w ∈ V^k` and `a`, the derivative `g ↦ D^k_a u(g)(w)` is a Schwartz function;
* its Schwartz seminorms are bounded locally uniformly in `a`.

Write `F_f = R.invariantIntegral 𝔥 P ν f`. Then:

(i) for every family some `E : T̃ → V → ℂ` has `(Y, a) ↦ E(x exp~ Y, a)` smooth at `(0, a₀)`
for every regular `x ∈ T̃'` and every `a₀`, and at every regular `x` the `k`-th derivative of
`a ↦ E(x, a)`, evaluated at `w`, is `F_{D^k u(w)}(x)` (for `k = 0`: `E(x, a) = F_{u_a}(x)`);

(ii) for every derivative word and weight `r ≥ 0` one finite sum of Schwartz seminorms bounds,
for every family, every `E` as in (i), every `k`, `w` and `a`, the weighted seminorm on `T̃'` of
`x ↦ D^k_a E(x, a)(w)` by that sum at `g ↦ D^k_a u(g)(w)`;

(iii) for every family some `E` as in (i) has `(Y, a) ↦ E(x exp~ Y, a)` smooth at `(0, a₀)` for
every `x ∈ T̃_{In-reg}` (`rhoCoverNoncompactRegularSet`), the set where no noncompact imaginary
root character is trivial. -/
def ParametricCompactCartanInvariantIntegralStatement : Prop :=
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
      -- (i) joint smoothness on `T̃' × V`
      (∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
          (u : V → R.zeroGroup → ℂ),
        (∀ (g : R.zeroGroup) (a : V),
          ContDiffAt ℝ ∞ (fun p : R.zeroGroupLieAlgebra × V => u p.2 (g * R.zeroGroupExp p.1))
            (0, a)) →
        (∀ (k : ℕ) (w : Fin k → V) (a : V),
          R.schwartzSpace d (fun g => iteratedFDeriv ℝ k (fun a' => u a' g) a w)) →
        (∀ (k : ℕ) (w : Fin k → V) (left right : List R.zeroGroupLieAlgebra) (s : ℝ) (a₀ : V),
          ∃ C : ℝ≥0, ∀ᶠ a in 𝓝 a₀,
            schwartzDerivativeSeminorm d left right s
              (fun g => iteratedFDeriv ℝ k (fun a' => u a' g) a w) ≤ C) →
        ∃ E : R.rhoCover 𝔥 P → V → ℂ,
          (∀ x ∈ R.rhoCoverRegularSet 𝔥 P, ∀ a₀ : V,
            ContDiffAt ℝ ∞ (fun p : R.cartanZeroLieAlgebra 𝔥 × V =>
              R.rhoCoverExtend 𝔥 P (fun y => E y p.2)
                (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) p.1)) (0, a₀)) ∧
          (∀ x ∈ R.rhoCoverRegularSet 𝔥 P, ∀ (k : ℕ) (w : Fin k → V) (a : V),
            iteratedFDeriv ℝ k (E x) a w =
              R.invariantIntegral 𝔥 P ν (fun g => iteratedFDeriv ℝ k (fun a' => u a' g) a w)
                x)) ∧
      -- (ii) seminorm bounds for the derivatives in the parameter
      (∀ (word : List (R.cartanZeroLieAlgebra 𝔥)) (r : ℝ), 0 ≤ r →
        ∃ (C : ℝ≥0) (n : ℕ) (left right : Fin n → List R.zeroGroupLieAlgebra) (s : Fin n → ℝ),
          ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
            (u : V → R.zeroGroup → ℂ),
          (∀ (g : R.zeroGroup) (a : V),
            ContDiffAt ℝ ∞ (fun p : R.zeroGroupLieAlgebra × V => u p.2 (g * R.zeroGroupExp p.1))
              (0, a)) →
          (∀ (k : ℕ) (w : Fin k → V) (a : V),
            R.schwartzSpace d (fun g => iteratedFDeriv ℝ k (fun a' => u a' g) a w)) →
          (∀ (k : ℕ) (w : Fin k → V) (left right : List R.zeroGroupLieAlgebra) (s : ℝ) (a₀ : V),
            ∃ C : ℝ≥0, ∀ᶠ a in 𝓝 a₀,
              schwartzDerivativeSeminorm d left right s
                (fun g => iteratedFDeriv ℝ k (fun a' => u a' g) a w) ≤ C) →
          ∀ E : R.rhoCover 𝔥 P → V → ℂ,
            (∀ x ∈ R.rhoCoverRegularSet 𝔥 P, ∀ a₀ : V,
              ContDiffAt ℝ ∞ (fun p : R.cartanZeroLieAlgebra 𝔥 × V =>
                R.rhoCoverExtend 𝔥 P (fun y => E y p.2)
                  (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) p.1)) (0, a₀)) →
            (∀ x ∈ R.rhoCoverRegularSet 𝔥 P, ∀ (k : ℕ) (w : Fin k → V) (a : V),
              iteratedFDeriv ℝ k (E x) a w =
                R.invariantIntegral 𝔥 P ν (fun g => iteratedFDeriv ℝ k (fun a' => u a' g) a w)
                  x) →
            ∀ (k : ℕ) (w : Fin k → V) (a : V),
              R.rhoCoverSchwartzSeminorm 𝔥 P (R.rhoCoverRegularSet 𝔥 P) word r
                  (fun x => iteratedFDeriv ℝ k (E x) a w) ≤
                (C : ℝ≥0∞) * ∑ i, schwartzDerivativeSeminorm d (left i) (right i) (s i)
                  (fun g => iteratedFDeriv ℝ k (fun a' => u a' g) a w)) ∧
      -- (iii) joint smooth extension across the walls of the compact roots
      (∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
          (u : V → R.zeroGroup → ℂ),
        (∀ (g : R.zeroGroup) (a : V),
          ContDiffAt ℝ ∞ (fun p : R.zeroGroupLieAlgebra × V => u p.2 (g * R.zeroGroupExp p.1))
            (0, a)) →
        (∀ (k : ℕ) (w : Fin k → V) (a : V),
          R.schwartzSpace d (fun g => iteratedFDeriv ℝ k (fun a' => u a' g) a w)) →
        (∀ (k : ℕ) (w : Fin k → V) (left right : List R.zeroGroupLieAlgebra) (s : ℝ) (a₀ : V),
          ∃ C : ℝ≥0, ∀ᶠ a in 𝓝 a₀,
            schwartzDerivativeSeminorm d left right s
              (fun g => iteratedFDeriv ℝ k (fun a' => u a' g) a w) ≤ C) →
        ∃ E : R.rhoCover 𝔥 P → V → ℂ,
          (∀ x ∈ R.rhoCoverNoncompactRegularSet 𝔥 P, ∀ a₀ : V,
            ContDiffAt ℝ ∞ (fun p : R.cartanZeroLieAlgebra 𝔥 × V =>
              R.rhoCoverExtend 𝔥 P (fun y => E y p.2)
                (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) p.1)) (0, a₀)) ∧
          (∀ x ∈ R.rhoCoverRegularSet 𝔥 P, ∀ (k : ℕ) (w : Fin k → V) (a : V),
            iteratedFDeriv ℝ k (E x) a w =
              R.invariantIntegral 𝔥 P ν (fun g => iteratedFDeriv ℝ k (fun a' => u a' g) a w)
                x))

end Langlands.RealReductive

end
