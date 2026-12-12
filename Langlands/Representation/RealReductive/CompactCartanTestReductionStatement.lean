import Langlands.Representation.RealReductive.CompactCartanInvariantIntegralStatement
import Langlands.Representation.RealReductive.RegularOrbitalWeightIntegrableStatement

/-! # Reduction of compact Cartan regularity to estimates for compact tests -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup Filter
open scoped ContDiff ENNReal NNReal Topology

universe u v

/-- Approximation in all mixed invariant seminorms, in the connected real points setting
of the compact Cartan problem. See Wallach (1988), 7.1.1, Theorem (1), p. 227. -/
def SchwartzSubmoduleCompactApproximationStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsConnectedRealPoints → ∀ (d : R.IwasawaCoordinates) (f : schwartzSubmodule d),
      ∃ a : ℕ → schwartzSubmodule d, (∀ j, HasCompactSupport (a j).val) ∧
        ∀ i, Tendsto (fun j => schwartzSeminormFamily d i (a j - f)) atTop (𝓝 0)

/-- Wallach (1988), 7.4.6, p. 247, in the form of unweighted estimates at regular
points for compact tests, using the lifted exponential derivatives. -/
def CompactCartanTestEstimateStatement : Prop :=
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
      ∀ word : List (R.cartanZeroLieAlgebra 𝔥),
        ∃ (C : ℝ≥0) (n : ℕ) (i : Fin n → List R.zeroGroupLieAlgebra ×
          List R.zeroGroupLieAlgebra × {s : ℝ // 0 ≤ s}),
        ∀ f : schwartzSubmodule d, HasCompactSupport f.val → ∀ x ∈ R.rhoCoverRegularSet 𝔥 P,
          ‖R.rhoCoverIteratedDerivative 𝔥 P word (R.invariantIntegral 𝔥 P ν f.val) x‖ ≤
            (C : ℝ) * ∑ k, schwartzSeminormFamily d (i k) f

/-- Compactly supported tests give smooth extensions through compact walls on the
ρ-cover. See Bouaziz (1994), §3.2, I2, pp. 579–580. -/
def CompactCartanTestExtensionStatement : Prop :=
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
      ∀ f : schwartzSubmodule d, HasCompactSupport f.val →
        ∃ E : R.rhoCover 𝔥 P → ℂ,
          R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverNoncompactRegularSet 𝔥 P) E ∧
            ∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = R.invariantIntegral 𝔥 P ν f.val x

/-- The passage from compact tests to the Schwartz space by uniform convergence of
all derivatives and pointwise identification of the orbital integrals. -/
def CompactCartanTestReductionStatement : Prop :=
  (∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    RegularOrbitalWeightIntegrableStatement R) →
  SchwartzSubmoduleCompactApproximationStatement.{u, v} →
  CompactCartanTestEstimateStatement.{u, v} →
  CompactCartanTestExtensionStatement.{u, v} →
  CompactCartanInvariantIntegralStatement.{u, v}

end Langlands.RealReductive

end
