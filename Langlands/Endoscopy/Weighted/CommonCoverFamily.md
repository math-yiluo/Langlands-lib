# Common covering maps in integral position

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 153–155, the representatives on the Levi side can be shared across
several ambient centralizers. `CommonTwists.Covers` records the integral
models and covering maps for such representatives. Its index is the twist,
so that the ambient group of a covering map may depend on that index.

`exists_covers` starts with a matching construction in integral position,
a compatible ambient realization, and an original centralizer point with
its direction, centralizer data, Borel and face comparison. It chooses
integral models using `exists_positioned`. The original face comparison
aligns the lower inclusion with the original intersection over the
separable closure. `aligned_large` then carries the original intersection
to the one at each twist. Both squares use the same rational lower Levi.
Their composite supplies `coverMapOfMatching` with the geometric alignment
needed to descend the comparison of covering Levis.

`exists_matching_covers` also makes the choices of position and matching.
It assumes the matching construction, coordinates and class results, their
field, pinning, chamber and regularity hypotheses, and compatibility of
the ambient realization for each possible matching. The original direction
selects a position whose projection, identification and index agree with
the given parabolic lift. The comparison in `CentralizerData.matching`
holds for every realization of its lower face. This lets the proof apply
it after `exists_positioned_matching` reselects the matching in integral
position. No transfer factor identity is required in this construction.
