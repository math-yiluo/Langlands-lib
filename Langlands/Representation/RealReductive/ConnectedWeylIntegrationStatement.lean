import Langlands.Representation.RealReductive.ConnectedWeylCartans
import Langlands.Representation.RealReductive.WeylIntegrationStatement

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration

universe u v

/-- Weyl integration on a topologically connected full group using representatives
covering the regular locus. -/
def ConnectedWeylIntegrationStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : Prop :=
  R.IsInnerType → ∀ [ConnectedSpace G], R.zeroGroup = ⊤ →
    ∀ (r : ℕ) (𝔥 : Fin r → LieSubalgebra ℝ R.lieAlgebra), R.IsWeylCartanFamily 𝔥 →
      ∀ (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
        (μH : ∀ j, Measure (R.cartanSubgroup (𝔥 j))) [∀ j, (μH j).IsHaarMeasure]
        [∀ j, IsMulRightInvariant (μH j)]
        (ν : ∀ j, Measure (LeftQuotient (R.cartanSubgroup (𝔥 j)))),
        (∀ j, IsCompatible (R.cartanSubgroup (𝔥 j)) μ (μH j) (ν j)) →
        ∀ f : R.zeroGroup → ℂ, Integrable f μ →
          (∀ j, (∀ᵐ (h : R.cartanSubgroup (𝔥 j)) ∂(μH j),
              Integrable (centralizingOrbitFunction (R.cartanSubgroup (𝔥 j)) (h : R.zeroGroup) f)
                (ν j)) ∧
            Integrable (fun h : R.cartanSubgroup (𝔥 j) =>
              |R.weylDiscriminant ((h : R.zeroGroup) : G)| *
                ∫ q, ‖centralizingOrbitFunction (R.cartanSubgroup (𝔥 j)) (h : R.zeroGroup) f q‖
                  ∂(ν j)) (μH j)) ∧
          ∫ x, f x ∂μ =
            ∑ j : Fin r, ((Nat.card (R.cartanWeylGroup (𝔥 j)) : ℂ)⁻¹ *
              ∫ h : R.cartanSubgroup (𝔥 j),
                ((|R.weylDiscriminant ((h : R.zeroGroup) : G)| : ℝ) : ℂ) *
                  cartanOrbitalIntegral (𝔥 j) (ν j) (h : R.zeroGroup) f ∂(μH j))

end Langlands.RealReductive
