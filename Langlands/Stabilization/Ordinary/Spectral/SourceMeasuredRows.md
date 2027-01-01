# Detecting the stable kernel with measured source rows

The application is the finite local factor of the unstable argument in
Arthur, *A stable trace formula III*, §5, Corollary 5.2(b), pp. 71–73.
`SourceMeasuredRows` connects the supported source tests and free height
cuts of `SourceFactor` to the local comparison `ProjectionLifts.FibreRows`.

For a `SourceFactor.Stable`, `evaluation` is the stable evaluation of a
regular point on the given supported compact test space. At the point's
free height `evaluation_sum` expands it as the sum of the ordinary rows
by `sourceFibreRow_sum`. On a window at a different height it vanishes.
Indeed, the cut fixes the window and kills that evaluation by
`sourceEval_freeCut`.

`Detects` says that vanishing at a specified set of regular points implies
vanishing of every stable evaluation on this test space. For example,
`detects_of_dense` proves this when the set is dense in the regular points
and the stable evaluation of each test varies continuously there, by
closedness of its zero set. Both density and continuity are hypotheses.
This distinction permits using points regular modulo the central torus
when comparing with the geometric fibres.

`sampled` uses only points of the specified set at the given height.
`sampled_fixed` sums the ordinary fixed-cut identities. On the window,
vanishing of these rows gives vanishing at all points of the specified
set since the other heights vanish automatically. Detection and the
ordinary expansion therefore give equality of the joint kernels on the
window in `Detects.nullPiece`. Rewriting the kernel in the component
cover from `SourceFactor.Stable.cover` gives `Detects.cover`.

`Measured` requires maps from the local points of each global component
to the source points. Equality of free source heights must imply equality
of the local heights modulo central directions. A measured fibre at such
a point must correspond to a point of the specified set, with equality
of the test evaluations up to a nonzero scalar. Each point of that set
must have a realization in each component. `Measured.fibreRows` then
proves the local comparison on every window. Off the selected height use
vanishing. At the selected height realize the point indexing any other
sampled row, and use equality of heights and reflexivity of stable relation
to verify `SameLevel`. This last result is independent of detection.
