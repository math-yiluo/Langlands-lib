import Langlands.Representation.RealReductive.WeylIntegrationStatement
import Langlands.Representation.RealReductive.SplitRankOne

/-! # The Weyl integration formula in split rank at most one -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration

universe u v

/-- The restriction of `WeylIntegrationStatement` to groups whose θ-stable Cartan subalgebras
have split rank at most one. -/
def WeylIntegrationRankOneStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsConnectedRealPoints →
    R.HasSplitRankAtMostOne →
    ∀ (r : ℕ) (𝔥 : Fin r → LieSubalgebra ℝ R.lieAlgebra),
      (∀ j, R.IsThetaStableCartan (𝔥 j)) →
      (∀ (i j : Fin r) (g : R.zeroGroup),
        (R.cartanSubgroup (𝔥 i)).map (MulAut.conj g).toMonoidHom = R.cartanSubgroup (𝔥 j) →
          i = j) →
      (∀ 𝔥' : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra 𝔥' →
        ∃ (j : Fin r) (g : R.zeroGroup),
          (R.cartanSubgroup 𝔥').map (MulAut.conj g).toMonoidHom = R.cartanSubgroup (𝔥 j)) →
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
