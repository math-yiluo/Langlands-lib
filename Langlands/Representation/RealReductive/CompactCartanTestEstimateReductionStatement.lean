import Langlands.Representation.RealReductive.CompactCartanTestReductionStatement
import Langlands.Representation.RealReductive.CartanRootCharacterExponential

/-! # Two inputs for derivative estimates on compact Cartan subgroups -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup Filter
open scoped NNReal _root_.Topology

universe u v

/-- The order-zero integral estimate away from the walls, in translated exponential charts.
See Wallach (1988), §§7.4.3–5, pp. 244–247. -/
def CompactCartanTestL1Statement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    ∀ hR : R.IsConnectedRealPoints,
    ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, ∀ hh : R.IsEllipticCartan 𝔥,
    ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), ∀ hP : R.IsCartanPositiveSystem 𝔥 P,
    ∀ (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
      (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
      (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))),
      IsCompatible (R.cartanSubgroup 𝔥) μ μH ν →
      letI := borel (R.cartanZeroLieAlgebra 𝔥)
      ∀ (m : Measure (R.cartanZeroLieAlgebra 𝔥)) [m.IsAddHaarMeasure],
        ∃ (U : Set (R.cartanZeroLieAlgebra 𝔥)) (_ : U ∈ 𝓝 0) (C : ℝ≥0) (q : ℕ)
          (s : {r : ℝ // 0 ≤ r}),
        ∀ f : schwartzSubmodule d, HasCompactSupport f.val → ∀ x : R.rhoCover 𝔥 P,
          ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ K : Set (R.cartanZeroLieAlgebra 𝔥),
          IsCompact K → K ⊆ U → (∀ Y ∈ K, ∀ α ∈ P,
            ε ≤ ‖((R.cartanRootCharacter 𝔥 α ((x * R.rhoCoverExp hR hh.1 hP Y :
              R.rhoCover 𝔥 P) : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) - 1‖) →
          ε ^ q * (∫ Y in K, ‖R.invariantIntegral 𝔥 P ν f.val
            (x * R.rhoCoverExp hR hh.1 hP Y)‖ ∂m) ≤
            (C : ℝ) * schwartzSeminormFamily d ([], [], s) f

/-- Regular smoothness and finite generation over central operators in the form of
bounded residual derivative orders. See Wallach (1988), §§7.4.4–6 and 7.A.4.2,
pp. 245–247 and 278–280. -/
def CompactCartanTestRadialStatement : Prop :=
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
      (∀ f : schwartzSubmodule d, HasCompactSupport f.val →
        R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverRegularSet 𝔥 P) (R.invariantIntegral 𝔥 P ν f.val)) ∧
      ∃ b : ℕ, ∀ (word : List (R.cartanZeroLieAlgebra 𝔥)) (s : {r : ℝ // 0 ≤ r}),
        ∃ (l : ℕ) (u : Fin l → List (R.cartanZeroLieAlgebra 𝔥)) (_ : ∀ j, (u j).length ≤ b)
          (C : ℝ≥0) (n : ℕ) (i : Fin n → List R.zeroGroupLieAlgebra ×
            List R.zeroGroupLieAlgebra × {r : ℝ // 0 ≤ r}),
        ∀ f : schwartzSubmodule d, HasCompactSupport f.val →
          ∃ g : Fin l → schwartzSubmodule d, (∀ j, HasCompactSupport (g j).val) ∧
            (∀ j, schwartzSeminormFamily d ([], [], s) (g j) ≤
              (C : ℝ) * ∑ k, schwartzSeminormFamily d (i k) f) ∧
            ∀ x ∈ R.rhoCoverRegularSet 𝔥 P,
              R.rhoCoverIteratedDerivative 𝔥 P word (R.invariantIntegral 𝔥 P ν f.val) x =
                ∑ j, R.rhoCoverIteratedDerivative 𝔥 P (u j)
                  (R.invariantIntegral 𝔥 P ν (g j).val) x

/-- The analytic implication giving uniform bounds up to all root walls. -/
def CompactCartanTestEstimateReductionStatement : Prop :=
  CompactCartanTestL1Statement.{u, v} → CompactCartanTestRadialStatement.{u, v} →
    CompactCartanTestEstimateStatement.{u, v}


end Langlands.RealReductive

end
