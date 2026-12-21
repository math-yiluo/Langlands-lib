# Rational characters in nested charts

In the height calculation in Waldspurger, *Endoscopie et changement de
caractéristique. Intégrales orbitales pondérées*, §5.3(6), p. 1789,
the two Levis use the same ambient character lattice. This module
derives the needed identification from `Chart.Restricts`.

For a chart `C`, `Chart.character_point` evaluates the weight of the
restriction of a rational character at a point of the pinned torus over
the separable closure. It gives the value of the character on the point
transported to the chart. Base change commutes with evaluation, and the
conjugating factors cancel in the commutative target.

Suppose `C.Restricts M h j` for a map from the group of `M` to that of
`C`. For a rational character of the latter group, `Chart.Restricts.character`
identifies the lattice element obtained from its pullback along `j` in
`M` with the element obtained directly in `C`. Indeed the torus clause
provides corresponding points and identifies the two lattice evaluations.
`Chart.character_ext` gives equality of characters from those values by
separation on a split torus over an infinite field, applied after base
change along the identity field extension.

Finally `Chart.reflection_character` uses `LeviHeight.restrict_coroot`.
The restriction vanishes on every coroot in the chart, so each associated
root reflection fixes it.
