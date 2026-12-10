import Langlands.Representation.RealReductive.RegularCharacter

/-! # Uniqueness and central covariance of the regular character on a norm-one group -/

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- On an inner-type group equal to its norm-one subgroup, the trace identity determines
the character function on the regular locus. If a central element acts by a scalar, left
translation by that element multiplies the regular character function by the same scalar. -/
def NormOneRegularCharacterStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] : Prop :=
  ∀ (hzero : R.zeroGroup = ⊤), R.IsInnerType →
    ∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
    ∀ (π : HilbertRepresentation.{v, w} G) (η : R.splitComponent →* ℂˣ),
      (∀ Θ Ψ : R.zeroGroup → ℂ,
        IsRegularCharacterFunction π η μ Θ → IsRegularCharacterFunction π η μ Ψ →
        Set.EqOn Θ Ψ {g : R.zeroGroup | R.IsRegular (g : G)}) ∧
      ∀ Θ : R.zeroGroup → ℂ, IsRegularCharacterFunction π η μ Θ →
        ∀ (z : Subgroup.center G) (c : ℂ), (∀ x : π.Space, π.action (z : G) x = c • x) →
          ∀ g : R.zeroGroup, R.IsRegular (g : G) →
            Θ (⟨(z : G), hzero.symm ▸ Subgroup.mem_top (z : G)⟩ * g) = c * Θ g

end Langlands.RealReductive
