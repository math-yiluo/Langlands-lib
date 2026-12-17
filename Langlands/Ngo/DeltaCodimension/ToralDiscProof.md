# Coordinates of a section over an extended formal disc

`Langlands.Ngo.DeltaCodimension.toralDisc` proves
[`ToralDiscStatement`](ToralDisc.md). Given a line frame, an outer torsor
section and invariant generators over the field `K` of the disc, it constructs
one chart over `K⟦t⟧`. For each field extension `K → Ω` and section over `Ω`,
it then obtains an `Ω`-algebra map from the invariant ring over `Ω` to
`Ω⟦t⟧` that computes all the coordinates of the local arc and recovers the
split point in the restricted frames.

In the proof of Proposition 5.7.2, Ngô restricts sections to truncated
neighbourhoods of points on the curve. This comparison supplies the local
coordinates before truncation. Surjectivity of the joint restriction map
and the codimension estimate are separate assertions. See Ngô,
*Le lemme fondamental pour les algèbres de Lie*, pp. 103–104, especially
the restriction map on p. 103 (source `ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).

## Construction and evaluation of the chart

First work over the original disc over `K`. The line frame removes the
line twist and the inverse outer chart removes the torsor twist.
`frames_apply` checks the composite on points by the adjunction between
composition and pullback in the slice. After restricting the two frames
it gives exactly `baseCoords`. Pasting the two scheme pullback squares
and transporting across this isomorphism gives `frame_square`.

The chosen generators give a second model of this pullback using the
[scalar extension squares](ToralDiscScalar.md). The map of the disc
to `Spec k` factors through `Spec K` by `disc_over`. Pasting
`coords_square` over `K⟦t⟧` with `base_square` over `K` therefore gives
`polynomial_square`. The canonical isomorphism between these two pullbacks
is the trivialization `chart`. Its second projection proves that it lies
over the disc. Its first projection, `chart_fst`, describes the underlying
point of the toral quotient over `k`.

Finally extend from `K` to `Ω` and evaluate the section. The point used
in `localArc` is the pullback lift `point`. Applying the formula for
`frames_apply` proves `point_frames`. In chart coordinates the point lies
over the given map on power series rings, so the composite with the
generator map lies over the prescribed constants in `Ω⟦t⟧`.
`exists_arc` now gives an invariant arc over `Ω`. Pulling its defining
identity back to functions and evaluating on a generator proves the
coordinate equation. Transitivity of scalar extension (`scalar_comp`),
`chart_fst` and `point_frames` give the asserted equality of scheme maps
over `k`.
