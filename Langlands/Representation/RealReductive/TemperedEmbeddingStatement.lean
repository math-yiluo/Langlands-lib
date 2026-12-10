import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.Character
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.Tempered

/-! # Induction presentations of irreducible tempered representations -/

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- For the full real points of a connected reductive group, an irreducible
tempered representation has a normalized induction presentation with fine
basic data. For a globally unitary action the equivalence is isometric and
the exponent is imaginary. In the slice-tempered case the split central
character determines the real part of the exponent. Clozel–Delorme 1990,
§2.1, printed pp. 198–199, gives the globally unitary case. -/
def TemperedEmbeddingStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ₀ : Measure R.zeroGroup) [Measure.IsHaarMeasure μ₀]
    (π : HilbertRepresentation.{v, w} G),
    R.IsConnectedRealPoints → π.IsIrreducible → IsTempered R π μ₀ →
    (π.IsUnitary →
      ∃ (P : ParabolicPair R) (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
        (ν : P.ComplexDual), P.IsCuspidal ∧ P.IsFineBasicData δ ν ∧
        (∀ a : P.splitPart, (ν a).re = 0) ∧
        let induced := P.normalizedInduction δ ν
        ∃ e : π.Space ≃ₗᵢ[ℂ] induced.Space, ∀ g x, e (π.action g x) = induced.action g (e x)) ∧
    (∀ ω : R.splitComponent →* ℂˣ, HasSplitCharacter R π ω →
      ∃ (P : ParabolicPair R) (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
        (ν : P.ComplexDual), P.IsCuspidal ∧ P.IsFineBasicData δ ν ∧
        (∀ H : R.lieSplitComponent, ∃ a : P.splitPart,
          (a : 𝔸) = ((H : R.lieAlgebra) : 𝔸) ∧
          (ν a).re = Real.log ‖(ω ⟨R.exp H, R.exp_mem_splitComponent H.property⟩ : ℂ)‖) ∧
        (∀ a : P.splitPart,
          (∀ H : R.lieSplitComponent, traceForm (a : 𝔸) ((H : R.lieAlgebra) : 𝔸) = 0) →
          (ν a).re = 0) ∧
        π.IsEquivalent (P.normalizedInduction δ ν))

end Langlands.RealReductive
