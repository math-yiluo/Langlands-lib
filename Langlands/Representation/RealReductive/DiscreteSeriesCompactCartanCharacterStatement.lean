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

private def restrictHilbertRepresentation (H : Subgroup G)
    (π : HilbertRepresentation.{v, w} G) : HilbertRepresentation.{v, w} H where
  Space := π.Space
  action := π.action.comp H.subtype
  continuous_action := π.continuous_action.comp
    (continuous_subtype_val.prodMap continuous_id)

private def hasParameterOnHarishChandraModule (S : RealReductiveGroup 𝔸 G)
    (𝔱 : LieSubalgebra ℝ S.lieAlgebra) (lam : 𝔱 →ₗ[ℝ] ℂ)
    (δ : HilbertRepresentation.{v, w} G) : Prop :=
  let ι := S.compactPartInclusion 𝔱
  ∃ (ρ : Representation ℂ S.maximalCompact (harishChandraSpace S δ.toFrechet))
    (dπ : S.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace S δ.toFrechet))
    (χ : S.envelopingCenter →ₐ[ℂ] ℂ),
    IsHarishChandraModuleOf S δ.toFrechet ρ dπ ∧
    S.IsInfinitesimalCharacterOfParameter 𝔱
      ((· ∘ₗ ι) '' S.positiveRootsOfForm 𝔱 lam) (lam ∘ₗ ι) 0 χ ∧
    ∀ z : S.envelopingCenter, Langlands.Archimedean.envelopingAction dπ z =
      algebraMap ℂ (Module.End ℂ (harishChandraSpace S δ.toFrechet)) (χ z)

/-- For a discrete series of `G` modulo `A_G` with connected `⁰G`, the regular character
on the compact Cartan subgroup of `⁰G` has the Harish-Chandra formula of some regular
parameter. This parameter also gives the infinitesimal character on the slice. -/
def DiscreteSeriesCompactCartanCharacterStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] : Prop :=
  ∀ (hR : R.IsInnerType) (_ : ConnectedSpace R.zeroGroup)
    (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
    let S := R.zeroReductive hR
    ∀ [MeasurableSpace S.zeroGroup] [BorelSpace S.zeroGroup]
      (𝔱 : LieSubalgebra ℝ S.lieAlgebra), S.IsCompactCartan 𝔱 →
    ∀ (π : HilbertRepresentation.{v, w} G) (η : R.splitComponent →* ℂˣ),
      π.IsIrreducible → IsDiscreteSeries R π μ → Continuous η →
      (∀ (a : R.splitComponent) (x : π.Space),
        π.action (a : G) x = (↑((η a)⁻¹) : ℂ) • x) →
      let δ := restrictHilbertRepresentation R.zeroGroup π
      ∃ (lam : 𝔱 →ₗ[ℝ] ℂ) (μ₀ : Measure S.zeroGroup) (Θ : R.zeroGroup → ℂ),
        Measure.map Subtype.val μ₀ = μ ∧ S.IsDiscreteSeriesOfParameter 𝔱 lam μ₀ δ ∧
        IsRegularCharacterFunction π η μ Θ ∧
        S.IsDiscreteSeriesCharacterFormula 𝔱 lam (fun g => Θ (g : R.zeroGroup)) ∧
        hasParameterOnHarishChandraModule S 𝔱 lam δ

end Langlands.RealReductive
