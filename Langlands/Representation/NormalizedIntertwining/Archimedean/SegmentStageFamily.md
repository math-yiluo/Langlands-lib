# Families of induced maps for the reversal inside segments

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentStageFamily`, namespace
`Langlands.NormalizedIntertwining.Archimedean.Stages`.

Segment `i` (`i < m`) consists of `k_i + 1` copies of a block `π_i` of `GL_{n_i + 1}(F)`. The
segment shape `segmentShape n k` refines the segment block shape `segmentBlockShape n k`, whose
block `i` has size `(k_i + 1)(n_i + 1)`. This module builds, from families of maps of
`(𝔤, K)`-modules for the segments, a family of induced maps on the segment shape. Its source is
the induction of the copies of the `π_i`, and its target is the induction of the reversed
copies.

## Notation

- `segRef n k` is the refinement of the segment block shape into `k_i + 1` blocks of size
  `n_i + 1` (`BlockShape.uniform`). `segRef' n k` is the same refinement reversed inside each
  segment (`permutedShape … Fin.revPerm`). `segInner n k π i` are the blocks `π_i, …, π_i`, and
  `segInner'` their reversal. `segPos` is `flattenBlockEquiv`, the position of block `a` of
  segment `i`.
- For a centre `c ∈ ℂ^m` and `s` a parameter of the segment shape:
  `segZ c s i = s(i, 0) - c_i` is the determinant twist of segment `i`, and
  `segU c s i = (a ↦ s(i, a) - segZ c s i)` is the parameter of the segment itself. Both are
  affine in `s` (`differentiable_segZ`, `differentiable_segU`).
- `segRevParam s` is `permutedParameter (segmentReversal k) s`, and `segRevParam_sub` shows that
  relative to the twist it is `permutedParameter Fin.revPerm (segU c s i)` on segment `i`.

## The induced numerators

For maps `A i u` of `(𝔤, K)`-modules from `I(π_i^{k_i+1}, u)` to the reversed induction, defined
for every parameter `u` of the segment, set `segT A c s i = inducedMapExtend (A i (segU c s i))`.
Then:

- `segStage_mem`: `stageMap C₀ (segZ c s) (⊗_i segT A c s i)` sends the `K`-finite functions of
  `I(π, s)` (block induction along the segment shape) to those of the reversed induction with
  parameter `segRevParam s`. This is `stageMap_flatten_mem_inducedKFinite` of
  `StageRestriction.md`.
- `segNum A c s` is the resulting map of `(𝔤, K)`-modules (`stageMap_mem_coefficientIntertwiners`),
  and `segNum_apply` gives its value.

## The compact chart

For families `P_i` (`MeromorphicFamily`) of the segments, the chart numerators combine into one
chart map. `chartUncurry` and `chartCurry` pass between compact charts and functions of pairs
`(k, y)`. `segTc P c s i` is the chart numerator of `P_i` at `segU c s i`, acting on functions
of pairs. `segChartFun` reads a compact chart of the segment shape as a function of the pairs
`(k_i, y_i)` of the segments, and `segChartTilde` reads a function on the segment block Levi
in the same way, dividing by the inducing characters.

- `segChart_identity`: on the span of products of the segment inductions, the flattened slice
  at `1` of `⊗_i segT` equals `⊗_i segTc` applied to the read function. Proof: on products this
  is the chart property of each `P_i`; extend by `prodSpan_induction`.
- `segChartFun_compactRestriction`: the read compact restriction of `f` is the read slice of
  `f` along the segment block shape (`slice_coarseLevi`, `slice_leviEmbedding_mul`).
- `segChartMap P c s` is the chart map. `segChartMap_compactRestriction` shows that it computes
  the compact restriction of `segNum` from that of `f` (`slice_flatten_stageMap`).
- `differentiable_finset_prod'` (a finite product of differentiable functions of a variable),
  `differentiable_tensorMap_segTc`, `segChartTilde_mem` and `segChart_differentiable` show that
  `s ↦ segChartMap P c s φ` is entire for every compact restriction `φ`.
- `segProj` is a linear left inverse of the compact restriction `compactRestriction₀` of the
  K-finite induction at parameter zero (`LinearMap.exists_leftInverse_of_injective`); it takes
  values in the induction at parameter zero. The compact restrictions at all parameters have a
  common image (`compactRestriction_changeExponents`, which transports the underlying function
  on the group by `changeExponents` from `s` to `0`). Hence the composite
  `compactRestriction₀ ∘ segProj` fixes the compact restriction of every K-finite vector at
  every parameter `s` (`compactRestriction_segProj`). The chart numerator of the family is
  `segChartMap P c s ∘ compactRestriction₀ ∘ segProj`. It is defined on all compact charts,
  agrees with `segChartMap` on compact restrictions (`segFamily_chart`), and is entire.

## The induced family

`segFamily P c hne` is a `MeromorphicFamily` from the induction of `flattenBlocks (segRef n k)
(segInner n k π)` to that of `flattenBlocks (segRef' n k) (segInner' n k π)`, with parameter
maps `id` and `segRevParam`. Its denominator is `∏_i (P i).den (segU c s i)` (`segFamily_den`),
and the hypothesis `hne` gives a point where the denominator is nonzero. Its numerator acts on
functions as `stageMap C₀ (segZ c s) (⊗_i inducedMapExtend ((P i).num (segU c s i)))`
(`segFamily_num_apply`).

## Source

This is induction in stages for the block inductions of `Archimedean/Basic.lean`, used by
Mœglin–Waldspurger (1989), §I.8, p. 633, and §I.11, p. 640, for the reversal inside segments.
