import Langlands.Stabilization.Local.WeightedReal.CommonTwist
import Langlands.Representation.RealReductive.ParabolicInductionParameters

/-! # Infinitesimal parameters and their size in the common compact picture -/

noncomputable section

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.RealReductive

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w r

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- The inducing size and split norm add exactly for a suitable seminorm
on the ambient Cartan dual. This controls affine spectral families uniformly. -/
def InducedParameterStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R), R.IsInnerType →
  ∀ T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra, P.zeroLevi.IsThetaStableCartan T →
    let TC := complexifiedLieSubalgebra T
    ∃ (H : LieSubalgebra ℝ R.lieAlgebra) (e : (P.splitPart × T) ≃ₗ[ℝ] H),
      R.IsCartanSubalgebra H ∧
      (∀ (a : P.splitPart) (t : T), ((e (a, t) : R.lieAlgebra) : 𝔸) =
        (a : 𝔸) + ((t : P.zeroLevi.lieAlgebra) : 𝔸)) ∧
      let HC := complexifiedLieSubalgebra H
      IsSplitCartan TC ∧ IsSplitCartan HC ∧
      (∀ (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (Λ₀ : TC →ₗ[ℂ] ℂ)
        (χ₀ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ),
        IsHarishChandraParameter TC Λ₀ χ₀ →
        HasInfinitesimalCharacterOnHarishChandraModule P.zeroLevi σ.toFrechet χ₀ →
        ∀ ν : P.ComplexDual, ∃ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
          IsHarishChandraParameter HC (P.inductionParameter e Λ₀ ν) χ ∧
          HasSpecifiedInfinitesimalCharacter R
            (harishChandraLieAction R (commonInduction P σ ν).toFrechet) χ) ∧
      ∀ q₀ : Seminorm ℂ (TC →ₗ[ℂ] ℂ), ∃ q : Seminorm ℂ (HC →ₗ[ℂ] ℂ),
        (∀ Λ₀ ν, q (P.inductionParameter e Λ₀ ν) = q₀ Λ₀ + ‖ν‖) ∧
        ∀ {A : Type r} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
          (j : A →ₗ[ℝ] P.ComplexDual), Function.Injective j →
        ∀ d : ℝ, 0 ≤ d → ∃ b : ℝ, 0 < b ∧ ∀ Λ₀ (ν : P.ComplexDual), ‖ν‖ ≤ d * (1 + q₀ Λ₀) →
          ∀ v : A, 1 + q₀ Λ₀ + ‖v‖ ≤ b * (1 + q (P.inductionParameter e Λ₀ (ν + j v)))

end Langlands.Stabilization.Local.WeightedReal
