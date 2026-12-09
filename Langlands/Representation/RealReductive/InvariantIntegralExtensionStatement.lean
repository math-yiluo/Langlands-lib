import Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement

/-!
# Smooth extension of the invariant integral when the more split orbital integrals vanish

The statement S14.4 of the design note `notes/representation/real-reductive-groups-design.md`
(work package WP14), the form of Harish-Chandra's jump relations used later in the work
package: if the regular orbital integrals of `f ∈ 𝒞(⁰G)` vanish on every θ-stable Cartan
subgroup of split rank larger than that of `H`, then the invariant integral `F_f^H` extends
from the regular set to a smooth Schwartz function on the whole ρ-cover `H̃`, with compact
support when `f` has compact support.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup

universe u v

/-- **Smooth extension of the invariant integral** (Knapp 1986, §XI.4, (11.36), printed
p. 402, and §XI.6, printed pp. 407–410; Bouaziz 1994, condition I3, printed p. 580, and
Théorème 3.3.1, printed p. 582; Shelstad 1979, p. 40). Let `R` have connected real points,
`𝔥` a θ-stable Cartan subalgebra with Cartan subgroup `H` of split rank `k`, `P` a positive
system, `ν` a measure on `H\⁰G` compatible with Haar measures `μ` on `⁰G` and `μH` on `H`, and
`f` in the Schwartz space `𝒞(⁰G)`. Suppose that for every θ-stable Cartan subalgebra `𝔥'` of
split rank greater than `k`, every Haar measure on `H' = R.cartanSubgroup 𝔥'` and every
compatible measure `ν'` on `H'\⁰G`, the orbital integral `∫ f(x⁻¹ h x) dν'` vanishes at every
`h ∈ H'` with `D(h) ≠ 0`. Then there is a function `E` on `H̃` that is smooth on all of `H̃`,
agrees with `F_f = R.invariantIntegral 𝔥 P ν f` at the regular points, has finite Schwartz
seminorms `sup_{H̃} (1 + σ)^r |∂(u) E|` for all `u` and `r ≥ 0`, and has compact support when
`f` has. -/
def InvariantIntegralExtensionStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsConnectedRealPoints →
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
