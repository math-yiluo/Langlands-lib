# Transport of central sections in a line frame

`lineArcCentre` proves the two conclusions of
[`LineArcCentreStatement`](LineArcCentre.md) with the character formula
abbreviated by `LineValues`. It uses the prescribed line frame $z$ and outer
lift $w$ over the arc throughout.

## The family and its reductions

Write $J$ for the group on the arc and $H$ for the pullback of the
centralizer at the coordinate of the base point in $z$. The isomorphism
$u\colon J\simeq H$ given by [`lineGroupIso`](LineGroupIso.md) transports
smoothness and affineness to $H$. Use the pullback of the outer torsor
section along $w$ in [`eval_on_arc`](../Local/RestrictCentre.md). This
supplies sections $y_\psi$ of $H$ whose reductions meet every rational
component. Take $x_\psi=u^{-1}y_\psi$ as the corresponding sections of $J$.

`transfer_central_sections` applies `rationalComponentEquiv` to the base
change of an isomorphism to the given $F$-point. For a prescribed component
of the target, choose a section reducing to the inverse image of that
component. By `baseChangeSectionHom_naturality`, transporting the section
then reducing gives the prescribed component. Applying this to $u^{-1}$
proves surjectivity for the family $x_\psi$.

## Evaluation after restriction

`ArcValues` expresses the character formula for a single section before
the line twist, in every cameral frame over an affine test with the
specified outer section. `LineValues` expresses the corresponding formula
for `framedTop` after the twist. `lineGroupIso_section` identifies the
coordinate of $x_\psi$ over the arc with $y_\psi$.

In `transport_values`, let $i$ be an affine test and $r$ a frame there.
`untwistTop` reads the toral lift of $r$ in the restriction of $z$.
The resulting frame has the same outer map. Since this map is $w\circ i$,
`lift_outer` identifies the outer section in `cameralTop` with the pullback
of the one used for $H$. Apply `ArcValues` in this cameral frame, using
`untwistHom` as the map between base coordinates. By `coord_restrict`,
the restriction of the coordinate of $x_\psi$ is the coordinate of its
restriction, exactly the input to the evaluation in `framedTop`. This
calculation uses the toral lift only on the test.
