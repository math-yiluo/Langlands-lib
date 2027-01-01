# Discriminant orders on the common Hitchin base

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 1.12.6 and
§§8.8.1–8.8.3, identifies the two characteristic spaces and uses the
transverse locus on their common Hitchin base. The following consequence
explains why a single test for simple discriminant zeros works for the pair.
We take the compatible toral comparison in `PairedCoefficients` as given.

`scale a` multiplies the coordinate on the discriminant line by a unit of
the ground field. The comparison of split root products in
`toralDiscriminant` gives an equality of algebra maps out of the polynomial
ring, hence a square of schemes. In the exceptional case of two empty root
systems both products are one and we take the scalar one. Pulling the square
back to the curve and applying uniqueness of descent in the outer torsor
gives `discriminant_square`. The discriminant line has trivial outer action.

`value_unit` evaluates the square on a test scheme. The multiplier is the
pullback of the constant polynomial with value `a`, hence a unit even on a
nonreduced test. Equivariance of the coefficient comparison identifies its
map in each frame of the twisting line bundle. This gives `framed_unit`
and, upon precomposition with a parameter over a field, `section_unit`.

For every power series arc, the image of the multiplier has order zero.
Additivity of order therefore gives `arc_order`, including the case of
infinite order. `series_order` specializes to a formal disc with a chosen
frame. The same arcs with the same frames witness `FramedSimple.HasArc` on
the two sides. On a smooth curve `simple_locus_eq` tests both opens at each
residue field point using `FramedSimple.mem_locus`. This is equality of
opens in the curve fibre for each corresponding pair of sections. It does
not assert any comparison of traces.
