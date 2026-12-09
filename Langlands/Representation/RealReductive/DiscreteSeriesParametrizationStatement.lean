import Langlands.Representation.Archimedean.RealGenericLargeReduction
import Langlands.Representation.RealReductive.DiscreteSeriesParameter
import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.ZeroReductive

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private def parametrizationOnSlice (S : RealReductiveGroup 𝔸 G)
    [MeasurableSpace S.zeroGroup] [BorelSpace S.zeroGroup] : Prop :=
  ∀ (μ : Measure S.zeroGroup), μ.IsHaarMeasure →
  ∀ (𝔱 : LieSubalgebra ℝ S.lieAlgebra), S.IsCompactCartan 𝔱 →
    let T := S.compactCartanSubgroup 𝔱
    let isRegular := fun lam => S.IsHarishChandraParameter 𝔱 lam ∧ S.IsRegularParameter 𝔱 lam
    (∀ δ : HilbertRepresentation.{v, w} G, δ.IsIrreducible → IsDiscreteSeries S δ μ →
      ∃ lam, isRegular lam ∧ S.IsDiscreteSeriesOfParameter 𝔱 lam μ δ) ∧
    (∀ lam : 𝔱 →ₗ[ℝ] ℂ, isRegular lam →
      ∃ δ : HilbertRepresentation.{v, w} G, S.IsDiscreteSeriesOfParameter 𝔱 lam μ δ) ∧
    (∀ (lam lam' : 𝔱 →ₗ[ℝ] ℂ) (δ δ' : HilbertRepresentation.{v, w} G),
      S.IsDiscreteSeriesOfParameter 𝔱 lam μ δ → S.IsDiscreteSeriesOfParameter 𝔱 lam' μ δ' →
      (δ.IsEquivalent δ' ↔ S.IsWeylConjugate 𝔱 lam lam')) ∧
    (∀ (lam : 𝔱 →ₗ[ℝ] ℂ) (δ : HilbertRepresentation.{v, w} G),
      S.IsDiscreteSeriesOfParameter 𝔱 lam μ δ →
      let ι := S.compactPartInclusion 𝔱
      ∃ (ρ : Representation ℂ S.maximalCompact (harishChandraSpace S δ.toFrechet))
        (dπ : S.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace S δ.toFrechet))
        (χ : S.envelopingCenter →ₐ[ℂ] ℂ),
        IsHarishChandraModuleOf S δ.toFrechet ρ dπ ∧
        S.IsInfinitesimalCharacterOfParameter 𝔱
          ((· ∘ₗ ι) '' S.positiveRootsOfForm 𝔱 lam) (lam ∘ₗ ι) 0 χ ∧
        ∀ z : S.envelopingCenter, Langlands.Archimedean.envelopingAction dπ z =
          algebraMap ℂ (Module.End ℂ (harishChandraSpace S δ.toFrechet)) (χ z)) ∧
    ∃ hZ : Subgroup.center G ≤ T,
      ∀ (lam : 𝔱 →ₗ[ℝ] ℂ) (δ : HilbertRepresentation.{v, w} G),
      S.IsDiscreteSeriesOfParameter 𝔱 lam μ δ →
      ∃ ξ : T →* ℂˣ, Continuous ξ ∧
        S.IsCharacterDifferential 𝔱 ξ (lam - RealReductiveGroup.rho (S.positiveRootsOfForm 𝔱 lam)) ∧
        ∀ (z : Subgroup.center G) (x : δ.Space),
          δ.action (z : G) x = ((ξ ⟨z, hZ z.property⟩ : ℂˣ) : ℂ) • x

/-- Discrete series of connected `⁰G` are parametrized by regular Harish-Chandra parameters
modulo the compact Weyl group. The parameter determines the infinitesimal character and
the action of the centre of `⁰G`. -/
def DiscreteSeriesParametrizationStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (hR : R.IsInnerType) (_ : ConnectedSpace R.zeroGroup),
    let S := R.zeroReductive hR
    ∀ [MeasurableSpace S.zeroGroup] [BorelSpace S.zeroGroup], parametrizationOnSlice.{u, v, w} S

end Langlands.RealReductive
