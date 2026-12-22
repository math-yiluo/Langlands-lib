# Fibres of the regular Levi quotient in ambient coordinates

Fix a `LeviQuotientChart` identifying a root datum $P$ with the roots $S$
in an ambient datum $D$ on the full character lattice. The discriminant of
the quotient point attached to an ambient vector $X$ is

$$
\prod_{i\in S} X(\alpha_i).
$$

`point_discriminant` evaluates the product defining `Ngo.rootDiscriminant`
and reindexes along the chart's root bijection. Both signs occur. This
formula makes the value independent of the chart and of the choice of
coefficient field. It is nonzero for every ambient regular vector.

For a point of the split toral space, `vector` evaluates each transported
linear character function. Composing the resulting vector with `lift`
recovers the point because the functions generate the algebra.
`point_eq` proves that its point in the invariant quotient depends only on
the ambient Levi orbit.

Suppose $P$ is reduced with finite root set and finite free lattices, its
base satisfies `Ngo.GoodCharacteristic` over the coefficient field and
the field of values is separably closed. For any invariant evaluation with
nonzero discriminant, `Ngo.toralRegularPoints` gives a lift to the toral
space and transitivity under the Weyl action. Applying `vector` gives
`exists_vector`. For `orbit_eq`, transport the Weyl element relating two
lifts back through `weyl_image` and evaluate its equality on every linear
character function. This proves that the fibre is one Levi orbit. The
hypothesis tests regularity only in the Levi, so this fibre statement alone
does not assert ambient regularity.
