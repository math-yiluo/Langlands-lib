# Common-universe association and the prescribed Levi embedding

This module proves the main step of point 3 of the Corollary of Renard 2026 VI.5.4,
printed p.175 / PDF p.181. This module assumes the full represented
association statement at coefficient universe `max u v`; it does not
prove that statement or the existence of a cuspidal embedding.

`exists_sameLevi_embedding_of_common_constituent` starts with an
irreducible supercuspidal representation `rho` of an actual Levi `M`, an
irreducible actual subquotient `sigma` of its normalized induction, and
an embedding of `sigma` into induction from some irreducible supercuspidal
`rho'` of another actual Levi `L`. The latter coefficient carrier may
have universe `max u v`, while the former has universe `v`.

Lift the carrier of `rho` by the field universe. The published lift
preserves irreducibility, and the actual Jacquet quotient equivalence
preserves every proper-parabolic vanishing test. The represented
induction comparison supplies an isomorphism between induction from
`rho` and from its lift in their common output category. Hence `sigma`
is an actual subquotient of both inductions in one carrier universe;
its supplied embedding supplies the second subquotient relation.
The common-constituent-to-association implication produces an actual
Levi isomorphism, its ambient inner-conjugation equation and an
equivariant linear equivalence between the lifted `rho` and `rho'`.
Compose that equivalence with the original carrier-lift equivalence.
The actual Jacquet/Frobenius conjugation argument in
`LeviConjugateEmbedding` then recovers a parabolic with exactly the
original Levi embedding `M -> G` and an embedding of `sigma` into its
normalized induction of the original `rho`.

The source route is the final paragraph of the cited corollary, using
VI.2.1 and VI.5.4 association. The universe lift and carrier comparisons
are implementation infrastructure derived from the published actual
functors. All field and carrier universes remain independent, and all
supercuspidality tests range over actual proper rational parabolics.
The module proves no proposition of VI.5.2–VI.5.4 unconditionally.
