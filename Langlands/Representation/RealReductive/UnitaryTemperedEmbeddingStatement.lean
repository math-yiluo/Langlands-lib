import Langlands.Representation.RealReductive.TemperedEmbeddingStatement

/-! # Induction presentations of unitary tempered representations -/

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory

universe u v w

/-- Every irreducible unitary tempered representation of the full real points of
a connected reductive group is isometrically equivalent to a normalized induction
with fine basic data and imaginary exponent. This is the unitary part of
`TemperedEmbeddingStatement` and the existence assertion of Clozel–Delorme 1990,
§2.1, printed p. 198, with the inducing data of printed p. 194. -/
def UnitaryTemperedEmbeddingStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ₀ : Measure R.zeroGroup) [Measure.IsHaarMeasure μ₀]
    (π : HilbertRepresentation.{v, w} G),
    R.IsConnectedRealPoints → π.IsIrreducible → IsTempered R π μ₀ → π.IsUnitary →
    ∃ (P : ParabolicPair R) (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
      (ν : P.ComplexDual), P.IsCuspidal ∧ P.IsFineBasicData δ ν ∧
      (∀ a : P.splitPart, (ν a).re = 0) ∧
      let induced := P.normalizedInduction δ ν
      ∃ e : π.Space ≃ₗᵢ[ℂ] induced.Space, ∀ g x, e (π.action g x) = induced.action g (e x)

end Langlands.RealReductive
