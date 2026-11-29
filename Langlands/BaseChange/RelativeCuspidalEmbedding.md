# Cuspidal induction witnesses on a product Levi

Let \(F\) be a finite extension of \(\mathbf Q_p\) with supplied local-field
topological data, and let `B` be a standard block shape of
\(\mathrm{GL}_n(F)\). `RelativeCuspidalEmbeddingStatement` says that an
irreducible smooth complex representation of `B.Levi F` is a subquotient of
an unnormalized relative induction from an irreducible cuspidal coefficient
on a standard Levi refining `B`. Smoothness and induction use the
product-Levi topology from the supplied data. The coefficient can be chosen
in the carrier universe of the original representation, independently of
the field universe.

The proof takes the normalized refined embedding supplied by
`normalizedRefinedQuasicuspidalEmbedding`, the normalized product-Levi form
of Bernstein–Zelevinsky, *Representations of the group GL(n,F) where F is
a non-Archimedean local field* (1976), Proposition 3.19 (printed p. 34).
Irreducible Levi admissibility makes the quasicuspidal coefficient cuspidal.
Bernstein–Zelevinsky, *Induced representations of reductive p-adic groups I*
(1977), §§1.7–1.8 and 2.1–2.4 (printed pp. 443–444 and 446), describe
transport across group isomorphisms, the positive half modulus and the
standard refinements. Twisting the coefficient by the relative half modulus
preserves irreducibility and cuspidality and identifies its unnormalized
relative induction with the normalized refined induction. The range of the
injective intertwiner maps onto the original representation by the inverse
on its range, giving the asserted subquotient.
