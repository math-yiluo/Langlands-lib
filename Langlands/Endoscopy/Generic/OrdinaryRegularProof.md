# Pulling roots back to the row torus

`ordinaryRegular` proves `OrdinaryRegularStatement`. By `OrdinaryGeometry`,
an image has a diagram, whose two end charts certify regularity of both
elements. Even a row without a rational image has a pinned torus
presentation by `OrdinaryContext.Rows`.

Let \(a:T_H\to T_S\) be the torus isomorphism in that presentation. Given
an \(H\)-root \(\alpha\), `CarriesRoots` gives an \(S\)-root \(\beta\)
whose pairing with \(a_*\nu\) equals the pairing of \(\alpha\) with
\(\nu\) for every cocharacter. The lattice pairings compute the exponents
of the two composites on the multiplicative group. Equality of those
exponents gives equality of the composites. Cocharacters of the split
torus detect morphisms, so \(\alpha=a^*\beta\).

For the pinned tangent \(v\), the map
\(\chi \mapsto [\varepsilon]\chi(v)\) from the character lattice to \(K\)
is \(\mathbb Z\)-linear.
Indeed the constant terms are one, so multiplication adds the infinitesimal
coefficients. Each root value is nonzero by the pullback just proved and
the defining regularity test on \(S\). `regularTorus_of_toral` now applies.
Replacing the conjugating element by its product with the inverse of a
stable conjugator keeps the same toral presentation for any stable mate.

Projecting from `OrdinaryFinite` gives the two image fibre conditions.
Conversely, suppose these conditions hold. Apply `stableReps` to each
regular row and to each element of a reverse image fibre, using its
diagram for regularity in the second case. The two resulting families of
stable class transversals supply the remaining clauses of `OrdinaryFinite`.
