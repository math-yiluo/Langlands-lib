import Langlands.Representation.Archimedean.HolomorphicInducedFamily
import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.Character
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.InnerType

/-! # Transport of basic induction data to fine data -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean (IsMinimalParabolicPair)
open MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- For the full real points of a connected reductive group, every basic
induced representation at a complex exponent is equivalent to one
with fine data and the same ordinary traces. The fine split component
contains the original one, and the added split directions in the zero
Levi carry an imaginary exponent. This is obtained from the unitary
tempered embedding for the Levi and induction in stages. See
Clozel–Delorme 1990, printed pp. 194 and 198. -/
def FineBasicTransportStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (R : RealReductiveGroup 𝔸 G)
    (P : ParabolicPair R) (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual),
    R.IsConnectedRealPoints → P.IsBasicData δ ν →
    ∃ (P' : ParabolicPair R) (δ' : HilbertRepresentation.{v, w} P'.zeroLeviSubgroup)
      (ν' : P'.ComplexDual) (h : P.splitPart ≤ P'.splitPart),
      P'.IsFineBasicData δ' ν' ∧ P.splitSubgroup ≤ P'.splitSubgroup ∧
      (∀ a : P.splitPart, ν' ⟨a, h a.property⟩ = ν a) ∧
      (∀ a : P'.splitPart,
        (∃ X : P.zeroLeviLieAlgebra, ((X : R.lieAlgebra) : 𝔸) = (a : 𝔸)) →
        (ν' a).re = 0) ∧
      (P.normalizedInduction δ ν).IsEquivalent (P'.normalizedInduction δ' ν') ∧
      (∀ (μ : Measure G) [Measure.IsHaarMeasure μ] (f : GlobalTestFunction R), ∃ c : ℂ,
        HasGlobalTrace (P.normalizedInduction δ ν) μ f c ∧
        HasGlobalTrace (P'.normalizedInduction δ' ν') μ f c) ∧
      ∀ P₀ : ParabolicPair R, IsMinimalParabolicPair P₀ → ∃ k : R.maximalCompact,
        P₀.parabolicSubgroup ≤ P'.parabolicSubgroup.map (MulAut.conj (k : G)).toMonoidHom

end Langlands.RealReductive
