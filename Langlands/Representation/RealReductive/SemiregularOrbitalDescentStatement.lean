import Langlands.Representation.RealReductive.InvariantIntegralJumpIdentityStatement
import Langlands.Representation.RealReductive.CartanRootCharacterExponential
import Langlands.Shimura.PEL.HarrisShelstadRankOneOrbitalLimit

/-! # Simultaneous descent at a semiregular element -/

set_option autoImplicit false

open Filter Topology Langlands.Shimura.KottwitzReal
open scoped ContDiff

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup

universe u v

/-- Local orbital descent for the jump data of Bouaziz (1994), §3.2, p. 580.
A single test on the rank-one model gives the invariant integrals on both
regular Cartan lines, after one relative change of normalization. -/
def SemiregularOrbitalDescentStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    ∀ hR : R.IsConnectedRealPoints,
    ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, ∀ hh : R.IsThetaStableCartan 𝔥,
    ∀ α : 𝔥 →ₗ[ℝ] ℂ, R.IsNoncompactImaginaryCartanRoot 𝔥 α →
    ∀ (T : R.cartanZeroLieAlgebra 𝔥) (U V : R.lieAlgebra),
      (α (R.cartanZeroToCartan 𝔥 T)).im = 1 → R.IsNoncompactCartanRootPlane α U V →
      ⁅U, V⁆ = (R.cartanZeroToCartan 𝔥 T : R.lieAlgebra) →
    ∀ (𝔥' : LieSubalgebra ℝ R.lieAlgebra) (V' : R.cartanZeroLieAlgebra 𝔥')
      (κ : R.cartanZeroLieAlgebra 𝔥 →ₗ[ℝ] R.cartanZeroLieAlgebra 𝔥'),
      (∀ X : R.lieAlgebra, X ∈ 𝔥' ↔
        ∃ Z : 𝔥, α Z = 0 ∧ ∃ b : ℝ, X = (Z : R.lieAlgebra) + b • V) →
      (V' : 𝔸) = (V : 𝔸) →
      (∀ Y : R.cartanZeroLieAlgebra 𝔥,
        (κ Y : 𝔸) = (Y : 𝔸) - (α (R.cartanZeroToCartan 𝔥 Y)).im • (T : 𝔸)) →
      ∀ hh' : R.IsThetaStableCartan 𝔥',
    ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), ∀ hP : R.IsCartanPositiveSystem 𝔥 P,
    ∀ x : R.rhoCover 𝔥 P,
      -- `x = (s, z)` lies on the wall of `α` and on no other wall
      ((R.cartanRootCharacter 𝔥 α (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) = 1 →
      (∀ β ∈ P, β ≠ α → β ≠ -α →
        ((R.cartanRootCharacter 𝔥 β (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) ≠ 1) →
    ∀ P' : Finset (𝔥' →ₗ[ℝ] ℂ), ∀ hP' : R.IsCartanPositiveSystem 𝔥' P',
    ∀ x' : R.rhoCover 𝔥' P',
      ((x' : R.cartanSubgroup 𝔥' × ℂˣ).1 : R.zeroGroup) =
        ((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) →
      x' ∈ R.rhoCoverImaginaryRegularSet 𝔥' P' →
    ∀ (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
      (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure]
      [IsMulRightInvariant μH] (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
      (μH' : Measure (R.cartanSubgroup 𝔥')) [μH'.IsHaarMeasure]
      [IsMulRightInvariant μH'] (ν' : Measure (LeftQuotient (R.cartanSubgroup 𝔥'))),
      IsCompatible (R.cartanSubgroup 𝔥) μ μH ν →
      IsCompatible (R.cartanSubgroup 𝔥') μ μH' ν' →
      ∃ c : ℂ, c ≠ 0 ∧
        ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f → HasCompactSupport f →
        ∃ φ : R.cartanZeroLieAlgebra 𝔥 × (ℝ × ℂ) → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
          ∀ᶠ p : R.cartanZeroLieAlgebra 𝔥 × ℝ in 𝓝 0, p.2 ≠ 0 →
            let a := (α (R.cartanZeroToCartan 𝔥 p.1)).im
            let y := x * R.rhoCoverExp hR hh hP (p.1 - a • T + p.2 • T)
            let y' := x' * R.rhoCoverExp hR hh' hP' (κ p.1 + p.2 • V')
            y ∈ R.rhoCoverRegularSet 𝔥 P ∧ y' ∈ R.rhoCoverRegularSet 𝔥' P' ∧
            R.invariantIntegral 𝔥 P ν f y =
              p.2 • rankOneNormalizedOrbitIntegral 1 (p.2, 0) (fun z => φ (p.1, z)) ∧
            c * R.invariantIntegral 𝔥' P' ν' f y' =
              |p.2| • rankOneNormalizedOrbitIntegral 1 (0, (|p.2| : ℝ)) (fun z => φ (p.1, z))

end Langlands.RealReductive
