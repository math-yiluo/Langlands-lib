import Langlands.Representation.RealReductive.CompactCentreTraceTransfer
import Langlands.Representation.RealReductive.Tempered

/-!
# Temperedness and discrete series under restriction to `⁰G`

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` of inner type and
`R₀ = R.zeroReductive hR`, the real reductive group `⁰G`, this module states, without proving
it, `CompactCentreTemperedStatement`: restriction `π ↦ π.restrict R.zeroGroup` to `⁰G` preserves
and reflects `IsUnitaryOnZeroGroup`, `IsTempered` and `IsDiscreteSeries` (module
`Langlands.Representation.RealReductive.Tempered`), for measures `μ` on `⁰G` and `μ₀` on
`R₀.zeroGroup` with `μ₀.map Subtype.val = μ`. No hypothesis on the action of the split
component is made.

Sources: Borel–Wallach 2000, 0.2.8, printed p. 4, and 0.3.1–0.3.2, printed p. 5; Wallach 1988,
1.3.2, printed p. 23, and 1.8.2, printed p. 39; Kottwitz 1992, (4.1), printed p. 660.
-/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- **Unitarity on `⁰G`, temperedness and discrete series under restriction to `⁰G`** (Borel–
Wallach 2000, 0.2.8, printed p. 4; Wallach 1988, 1.8.2, printed p. 39; Kottwitz 1992, (4.1),
printed p. 660). For every linear real reductive group `R` of inner type, with
`R₀ = R.zeroReductive hR`, and every Hilbert representation `π` of `G`:
`π` is unitary on `⁰G` if and only if `π|⁰G` is unitary on `R₀.zeroGroup`; and for measures `μ`
on `⁰G` and `μ₀` on `R₀.zeroGroup`, each with its Borel structure, with
`μ₀.map Subtype.val = μ`, `π` is tempered (respectively in the discrete series) for `μ` if and
only if `π|⁰G` is tempered (respectively in the discrete series) for `μ₀`. -/
def CompactCentreTemperedStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (hR : R.IsInnerType)
    (π : HilbertRepresentation.{v, w} G),
    (IsUnitaryOnZeroGroup R π ↔
      IsUnitaryOnZeroGroup (R.zeroReductive hR) (π.restrict R.zeroGroup)) ∧
    ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
      [MeasurableSpace (R.zeroReductive hR).zeroGroup]
      [BorelSpace (R.zeroReductive hR).zeroGroup]
      (μ : Measure R.zeroGroup) (μ₀ : Measure (R.zeroReductive hR).zeroGroup),
      μ₀.map Subtype.val = μ →
      (IsTempered R π μ ↔ IsTempered (R.zeroReductive hR) (π.restrict R.zeroGroup) μ₀) ∧
      (IsDiscreteSeries R π μ ↔
        IsDiscreteSeries (R.zeroReductive hR) (π.restrict R.zeroGroup) μ₀)

end Langlands.RealReductive
