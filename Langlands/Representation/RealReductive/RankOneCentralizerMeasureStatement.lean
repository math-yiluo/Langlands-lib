import Langlands.Representation.RealReductive.CartanCentralizerDescentStatement
import Langlands.Representation.RealReductive.InvariantIntegralJumpIdentityStatement
import Langlands.Shimura.PEL.HarrisShelstadRankOneOrbitalLimit

/-! # The invariant measures on the two rank-one orbits of a semiregular centralizer -/

set_option autoImplicit false

open Filter Topology
open scoped ContDiff

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup

universe u v

open Langlands.Shimura.KottwitzReal

/-- The two centralizer orbital measures in a normalized root plane agree up to
fixed scalars with the normalized fiber measures in the indefinite model. -/
def RankOneCentralizerMeasureStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsConnectedRealPoints →
    ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, ∀ _hh : R.IsThetaStableCartan 𝔥,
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
      ∀ _hh' : R.IsThetaStableCartan 𝔥',
    ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), ∀ _hP : R.IsCartanPositiveSystem 𝔥 P,
    ∀ x : R.rhoCover 𝔥 P,
      -- `x = (s, z)` lies on the wall of `α` and on no other wall
      ((R.cartanRootCharacter 𝔥 α (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) = 1 →
      (∀ β ∈ P, β ≠ α → β ≠ -α →
        ((R.cartanRootCharacter 𝔥 β (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) ≠ 1) →
    let s : R.zeroGroup := x.val.1
    ∀ (η : Measure (LeftQuotient (R.cartanDescentSubgroup s 𝔥)))
      (η' : Measure (LeftQuotient (R.cartanDescentSubgroup s 𝔥'))),
      R.IsCartanDescentMeasure s 𝔥 η → R.IsCartanDescentMeasure s 𝔥' η' →
      ∃ (a a' : ℂ) (j : (ℝ × ℂ) →ₗ[ℝ] 𝔸), a ≠ 0 ∧ a' ≠ 0 ∧ Function.Injective j ∧
        ∀ F : 𝔸 → ℂ, Continuous F → HasCompactSupport F →
        ∀ (Y : R.cartanZeroLieAlgebra 𝔥) (t : ℝ), t ≠ 0 →
          let K := Y - (α (R.cartanZeroToCartan 𝔥 Y)).im • T
          let φ := fun z => F ((K : 𝔸) + j z)
          R.cartanDescentIntegral s 𝔥 η (K + t • T) F =
            a * rankOneNormalizedOrbitIntegral 1 (t, 0) φ ∧
          R.cartanDescentIntegral s 𝔥' η' (κ Y + t • V') F =
            a' * rankOneNormalizedOrbitIntegral 1 (0, (|t| : ℝ)) φ

end Langlands.RealReductive
