# Comparing Harris Weil orbit representatives

Throughout, `Z` is an admissible CM base, and the objects over it are
positive polarized actions with their Weil-compatible adelic frames at
geometric points. `harrisWeilFrameOrbitMk` sends a frame to the raw Harris
orbit it represents at a Harris level.

## Isogenies

Let `X` and `Y` be two positive polarized actions over `Z`. The isogeny
considered is an isomorphism `e` of their rational algebra actions that
satisfies the polarization multiplier equation `PolarizedWeilLevel.Multiple`
for a nonzero rational number `q`. `harrisWeilFrameIsogeny` applies it to
frames. By `harrisWeilFrameIsogeny_apply`, the value of the image frame at a
source vector is the rational Tate map of the underlying rational
homomorphism applied to the value of the original frame. An integral
isomorphism whose rationalization is that homomorphism can therefore be used
to compute it.

`harrisWeilLevelIso_raw_mk` concerns the transport `levelIso` of
monodromy-fixed levels along such an isogeny. The source level is an element
of the monodromy-fixed level set of `X` at the geometric point. If a frame
represents the raw orbit underlying that level, the image of the frame
represents the raw orbit underlying the transported level.

## Equal geometric point maps

Let `a` and `b` be two equal maps from the spectrum of one algebraically
closed field to `Z`. `harrisWeilFramePointEq` and `harrisWeilOrbitPointEq`
reindex frames and raw orbits along the equality. On each source vector the
frame comparison is the Tate test comparison `rationalTestEq`, and the orbit
comparison reindexes frame representatives.

`harrisWeilRawOrbitPointEquiv_hom_eq` takes one supplied realization `Q` of
the raw-orbit monodromy action of `X` at a reference geometric point, and
two maps over `Z` from the same field spectrum into the same realizing
scheme `Q.over`, one over `a` and one over `b`. If the raw orbits they
represent correspond under the reindexing, the two maps to `Q.over` are
equal. After identifying the two base maps, the proof uses injectivity of
`harrisWeilRawOrbitPointEquiv`, which sends maps into the common realization
over the geometric base point to their raw orbits.
