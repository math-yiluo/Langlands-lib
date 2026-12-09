import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.TemperedXi
import Mathlib.MeasureTheory.Group.Measure

/-!
# The `L^{2+ε}` and `Ξ` forms of temperedness agree for irreducible admissible representations

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` of inner type, this module
states, and does not prove, `TemperedLpXiStatement`: for every Haar measure `μ` on
`⁰G = R.zeroGroup` (with its Borel σ-algebra), all Iwasawa coordinates `d` and every
irreducible Hilbert representation `π` of `G` that is admissible for `K = R.maximalCompact`,

* `IsTempered R π μ` (unitary on `⁰G`, with the coefficients `g ↦ ⟪v, π(g) w⟫` of `K`-finite
  `v, w` in `L^p(⁰G, μ)` for every real `p > 2`) holds if and only if
* `IsTemperedXi R π d` (unitary on `⁰G`, with each such coefficient bounded on `⁰G` by a
  multiple of Harish-Chandra's spherical function `Ξ = RealReductiveGroup.sphericalXi d`).

This is the equivalence of conditions (a) and (d) of Knapp 1986, Theorem 8.53 (§VIII.14,
printed p. 260), which Knapp proves for an irreducible admissible representation of a linear
connected reductive group with compact centre (his standing hypothesis from §VIII.7, printed
p. 226), here on `⁰G` and for possibly disconnected `G` with possibly noncompact centre;
passing to `⁰G` removes the compact-centre restriction on the ambient group. The predicates
`IsTempered` and `IsTemperedXi`, of the modules `Langlands.Representation.RealReductive.Tempered` and
`Langlands.Representation.RealReductive.TemperedXi`, are used unchanged; both contain the
unitarity on `⁰G` (`IsUnitaryOnZeroGroup`), and the statement makes no other unitarity
hypothesis.
-/

set_option autoImplicit false

universe u v w

namespace Langlands.RealReductive

open MeasureTheory

/-- **The `L^{2+ε}` and `Ξ` forms of temperedness agree** (Knapp 1986, §VII.11, printed
p. 198, property (1), and Theorem 8.53, (a) ⇔ (d), §VIII.14, printed pp. 260–266, there for a
linear connected reductive group with compact centre, the standing hypothesis of §VIII.7,
printed p. 226, and for all of `G`; here on `⁰G`): for every linear real reductive group
`R : RealReductiveGroup 𝔸 G` of inner type (`R.IsInnerType`), every Haar measure `μ` on
`⁰G = R.zeroGroup` for its Borel σ-algebra, all Iwasawa coordinates `d : R.IwasawaCoordinates`
and every Hilbert representation `π : HilbertRepresentation G` that is irreducible
(`π.IsIrreducible`) and admissible for `K = R.maximalCompact`
(`Langlands.Archimedean.IsAdmissible π.action R.maximalCompact`), `π` is tempered in the
`L^{2+ε}` form, `IsTempered R π μ`, if and only if it is tempered in the `Ξ` form,
`IsTemperedXi R π d`. -/
def TemperedLpXiStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsInnerType →
      ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup),
        μ.IsHaarMeasure →
          ∀ (d : R.IwasawaCoordinates) (π : HilbertRepresentation.{v, w} G),
            π.IsIrreducible →
              Langlands.Archimedean.IsAdmissible π.action R.maximalCompact →
                (IsTempered R π μ ↔ IsTemperedXi R π d)

end Langlands.RealReductive
