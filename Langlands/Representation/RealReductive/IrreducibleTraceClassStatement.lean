import Langlands.Representation.RealReductive.Character
import Langlands.Representation.RealReductive.GlobalCharacterStatement
import Langlands.Representation.RealReductive.InnerType

/-! # Trace class and the global character of an irreducible admissible representation -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean MeasureTheory

universe u v w

/-- For a linear real reductive group of inner type, an irreducible admissible
Hilbert representation has `K`-type multiplicities at most the dimensions of
the types. It has a global character on ordinary tests and trace-class slice
operators for a compatible split character. See Knapp 1986, the remark after
Theorem 10.2, printed p. 334, and Vogan 1981, Lemma 4.1.5, printed p. 139. -/
def IrreducibleTraceClassStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v, w} G),
    R.IsInnerType → π.IsIrreducible →
    Langlands.Archimedean.IsAdmissible π.action R.maximalCompact →
    HasKTypeMultiplicityBound R π 1 ∧
      (∀ (μG : Measure G) [Measure.IsHaarMeasure μG], HasGlobalCharacter R π μG) ∧
      (∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
        (μ₀ : Measure R.zeroGroup) [Measure.IsHaarMeasure μ₀]
        (χ : R.splitComponent →* ℂˣ), HasSplitCharacter R π χ⁻¹ →
        ∀ f : TestFunction R χ, ∃ c : ℂ, HasTraceOn π.action R.zeroGroup μ₀ f c)

end Langlands.RealReductive
