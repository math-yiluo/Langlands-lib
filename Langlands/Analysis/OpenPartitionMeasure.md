# Measures glued along a countable partition into open pieces

Module `Langlands.Analysis.OpenPartitionMeasure`.

A topological space `X` is often given as a disjoint union of open pieces, each
identified with a known space: for example a homogeneous space under an adelic group that
splits into countably many open orbits, each orbit being a quotient `H\G`. A measure on
`X` is then specified piece by piece. This module records the elementary facts that make
this work: such a measure exists, it is unique, and the usual regularity properties pass
from the pieces to `X`. They are standard point-set topology and measure theory and follow
no particular source.

## Definitions

- `IsOpenPartition e`, for a family `e i : Q i → X` of maps from topological spaces,
  means that every `e i` is an open embedding (`isOpenEmbedding`), that the ranges of
  distinct `e i` are disjoint (`disjoint`), and that every point of `X` lies in some range
  (`cover`). The index type is arbitrary in the definition. Countability is assumed only
  where it is needed.
- `glueMeasure e ν` is the measure `∑ᵢ (e i)₊ ν i` on `X`, the sum
  (`MeasureTheory.Measure.sum`) of the pushforwards of measures `ν i` on the pieces.

## Results

Topology, for an open partition `h : IsOpenPartition e`:

- `preimage_image_of_ne`: for `i ≠ j` the preimage under `e j` of a set `e i '' s` is
  empty.
- `iUnion_image_preimage`: every set `A ⊆ X` is the union of the sets
  `e i '' (e i ⁻¹' A)`.
- `isClopen_range`: each range is open and closed, because its complement is the union of
  the other ranges. Hence `isClosedEmbedding`: each `e i` is also a closed embedding.
- `t2Space`, `locallyCompactSpace`: `X` is Hausdorff or locally compact when all pieces
  are. Two points of the same piece are separated by the images of separating sets of the
  piece, and two points of different pieces by the two ranges. A compact neighbourhood in
  a piece maps to a compact neighbourhood in `X`.
- `secondCountableTopology`: for a countable index type, `X` is second countable when all
  pieces are (Mathlib's `secondCountableTopology_of_countable_cover`, applied to the
  ranges, which are homeomorphic to the pieces).

Measures, with Borel σ-algebras on `X` and on the pieces:

- `measurableEmbedding`: each `e i` is a measurable embedding.
- `glueMeasure_image`: `glueMeasure e ν (e i '' s) = ν i s` for every measurable
  `s ⊆ Q i`. Only the `i`-th summand contributes, by injectivity of `e i` and
  disjointness of the ranges.
- `measure_eq_tsum`: for a countable index type, every measure `μ` on `X` satisfies
  `μ A = ∑' i, μ (e i '' (e i ⁻¹' A))` for measurable `A`. The sets `e i '' (e i ⁻¹' A)`
  partition `A` into measurable pieces.
- `eq_glueMeasure` (uniqueness): for a countable index type, a measure `μ` with
  `μ (e i '' s) = ν i s` for all `i` and all measurable `s` equals `glueMeasure e ν`.
  Together with `glueMeasure_image`, this says that `glueMeasure e ν` is the unique
  measure restricting to `ν i` on every piece.
- `isOpenPosMeasure_glueMeasure`: if every `ν i` is positive on nonempty open sets, so is
  the glued measure. A nonempty open set meets some piece in a nonempty open set.
- `isFiniteMeasureOnCompacts_glueMeasure`: if the pieces are Hausdorff and every `ν i` is
  finite on compacts, so is the glued measure. A compact set meets only finitely many
  ranges (they form a disjoint open cover), and its intersection with a range is
  `e i` of a compact set, because `e i` is a closed embedding.
- `regular_glueMeasure`: for a countable index type, with pieces that are Hausdorff,
  locally compact and second countable and measures finite on compacts, the glued measure
  is regular. By the results above, `X` is Hausdorff, locally compact and second
  countable, hence metrizable and σ-compact. Mathlib's instance
  `Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure` then applies.
