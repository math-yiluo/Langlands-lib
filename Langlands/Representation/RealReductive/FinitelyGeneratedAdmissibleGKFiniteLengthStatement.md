# Finite length of finitely generated admissible modules

`Langlands.RealReductive.GKModule.IsFinitelyGenerated` uses the action of
`U(𝔤_ℂ)` induced by the Lie algebra action on a bundled `(𝔤_ℂ, K)`-module.
It means that finitely many vectors span the whole carrier over this
enveloping algebra.

`Langlands.RealReductive.FinitelyGeneratedAdmissibleGKFiniteLengthStatement`
asserts that a finitely generated admissible module for an inner-type real
reductive group satisfies the ascending and descending chain conditions on
subspaces stable under both actions. It applies to arbitrary infinitesimal
support. This is S2.4a of the real reductive groups design note.

Source — Nolan R. Wallach, *Real Reductive Groups I*, Academic Press, 1988,
Theorem 4.2.1, p. 112, with the Jacquet functor construction on pp. 109–111.
