import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.InnerType

/-! # The discrete-series embedding of tempered representations -/

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory

universe u v w

/-- Every irreducible unitary tempered representation of the full real points of a
connected reductive group embeds isometrically in normalized induction from a unitary
discrete series of a cuspidal zero Levi, with imaginary exponent. This is the Hilbert
form of the constituent assertion in Langlands, §4, Lemma 4.10, in the UBC typeset
version, pp. 75–76. Knapp 1986, Theorem 8.53(a), (c), printed pp. 260–261, gives
the connected linear case with compact centre. -/
def TemperedDiscreteSeriesEmbeddingStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [Measure.IsHaarMeasure μ]
    (π : HilbertRepresentation.{v, w} G),
    R.IsConnectedRealPoints → π.IsIrreducible → π.IsUnitary → IsTempered R π μ →
    ∃ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
      (ν : P.ComplexDual), P.IsCuspidal ∧ P.zeroLevi.IsIrreducibleDiscreteSeries σ ∧
      σ.IsUnitary ∧ (∀ a : P.splitPart, (ν a).re = 0) ∧
      let induced := P.normalizedInduction σ ν
      ∃ e : π.Space →ₗᵢ[ℂ] induced.Space, ∀ g x, e (π.action g x) = induced.action g (e x)

end Langlands.RealReductive
