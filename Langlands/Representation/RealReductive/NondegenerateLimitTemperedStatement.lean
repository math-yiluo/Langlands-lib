import Langlands.Representation.RealReductive.LimitOfDiscreteSeries
import Langlands.Representation.RealReductive.Tempered

/-! # Unitary nondegenerate limits of discrete series are tempered -/

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory

universe u v w

/-- A nondegenerate limit of discrete series of a linear real reductive group `H`
(`IsNondegenerateLimit`) that is unitary in its given norm is tempered on the zero
group of `H` for every Haar measure there. For a connected group the limits with
nondegenerate data are irreducible tempered unitary representations up to
infinitesimal equivalence (Knapp 1986, Theorem 12.26 (a), (b), printed p. 460, and
Corollary 12.27, printed p. 461). Infinitesimally equivalent irreducible unitary
representations are unitarily equivalent (Wallach 1988, Theorem 3.4.11, printed
pp. 85–86). -/
def NondegenerateLimitTemperedStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (H : Type v) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (R : RealReductiveGroup 𝔸 H)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [Measure.IsHaarMeasure μ]
    (δ : HilbertRepresentation.{v, w} H),
    R.IsNondegenerateLimit δ → δ.IsUnitary → IsTempered R δ μ

end Langlands.RealReductive
