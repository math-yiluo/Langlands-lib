# Semilinear transport of arithmetic Artin actions

For finite abelian extensions of nonarchimedean local fields, let the
isomorphisms `e` of the bases and `f` of the extensions commute with the
structure maps. If `e` preserves the valuation order, `f` intertwines the
action of `arithmeticFiniteArtin` at a unit with that at its image under `e`.
All four fields may lie in independent universes.

`arithmeticFiniteArtin_semilinear` applies NYLL's
`LocalClassFieldTheory.Universe.abelianLocalArtinMonoidHom_semilinear_action`
to the inverse unit, using `PreservesValuationOrder.semilinear`. Inversion
commutes with `Units.map`, giving the Library's arithmetic normalization
on both sides.
