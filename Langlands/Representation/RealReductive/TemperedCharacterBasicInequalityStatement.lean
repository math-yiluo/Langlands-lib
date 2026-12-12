import Langlands.Representation.RealReductive.RegularCharacter
import Langlands.Representation.RealReductive.SphericalFunction
import Langlands.Representation.RealReductive.Tempered

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- Harish-Chandra's basic inequality for irreducible tempered characters when the
norm-one group is the whole group. Derived from Wallach (1988), §§8.5.3 and 8.6.1–3,
printed pp. 314 and 320–322, with temperedness expressed by coefficient integrability. -/
def TemperedCharacterBasicInequalityStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] : Prop :=
  R.IsInnerType → R.zeroGroup = ⊤ →
  ∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ (π : HilbertRepresentation.{v, w} G) (Θ : R.zeroGroup → ℂ),
    π.IsIrreducible → IsTempered R π μ → IsRegularCharacterFunction π 1 μ Θ →
    ∃ C d : ℝ, 0 ≤ C ∧ 0 ≤ d ∧ ∀ x : R.zeroGroup, R.IsRegular (x : G) →
      Real.sqrt |R.weylDiscriminant (x : G)| * ‖Θ x‖ ≤
        C * (1 + R.cartanLength (x : G)) ^ d

end Langlands.RealReductive
