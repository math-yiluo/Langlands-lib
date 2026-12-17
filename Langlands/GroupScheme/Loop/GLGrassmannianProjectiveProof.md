# Transporting projective stages to framed torsors

`glGrassmannianProjective` proves `GLGrassmannianProjectiveStatement`.
It gives the general linear case of the ind-projective presentation in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
**111** (2010), §3.1, p. 39, over any field and for every commutative
algebra over that field.

`glGrassmannianProjectiveOfLattices` uses the natural lattice comparison
and the projective presentation by bounded lattices. Keep the schemes and
transition maps of that presentation and compose the point maps with the
bijections from lattices to framed torsor classes. Injectivity follows by
composition. For naturality apply the inverse bijection at the new test
algebra. The pullback formula for its underlying submodule identifies it
with the lattice extension used by the old point maps. Compatibility with
transitions follows by applying the same bijection at both bounds. To
exhaust the torsor classes, take the inverse image of a class and choose a
stage containing that lattice. Projectivity and closedness are unchanged.

The proof applies `glGrassmannianProjectiveOfLattices` to
`latticeComparison` and `latticeProjective`. Thus the schemes used here
are the ones for symmetric lattice bounds. The conclusion requires only
the existence of the projective presentation.
