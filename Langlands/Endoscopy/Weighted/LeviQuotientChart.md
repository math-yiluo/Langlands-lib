# Comparing toral jets in ambient and Levi coordinates

`LeviQuotientChart D S P` records a character lattice isomorphism from
the ambient datum $D$ to a root datum $P$ of the Levi, and a bijection of
the roots of $P$ with $S$. Both the roots and the coroot functionals must
match. The entire character lattice is used, including the central
directions. The identity gives a chart for the full group. A choice of
`LeviCoordinates` for a split pinning gives a chart by forgetting the group
scheme. This permits the coefficient field of polynomial functions to be
chosen independently of the field of the pinning.

As in `KostantLevi`, conjugation by the lattice isomorphism carries each
ambient reflection indexed by $S$ to the corresponding reflection of $P$.
Taking generated subgroups identifies the ambient Levi Weyl subgroup
with the image of the Weyl group of $P$ in lattice automorphisms.

`functions` is the algebra isomorphism induced by the lattice isomorphism
and its inverse. On the linear generators it intertwines any corresponding
pair of Weyl elements. The subgroup equality therefore proves that it
transports invariant polynomials in both directions.

`lift` evaluates a polynomial in the new coordinates by pulling it back to
the ambient lattice. Restriction to the invariant algebra gives `point`.
The theorem `jet_iff` identifies the bound `LeviInvariantJet` on ambient
invariants with `JetValues` on the two quotient points at exactly the same
depth. Over a finite coefficient field, `integral` uses `toralValue_integral`
to deduce integral values of all quotient functions from the character bounds.
