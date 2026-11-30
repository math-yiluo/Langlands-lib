# Dévissage for relative twisted Jacquet traces

`realizesLeviJacquetTrace_of_irreducible` extends a common test identity on
irreducible admissible twisting pairs to admissible finite-length pairs.

For a finite semisimple representation, its irreducible summands resolve
the identity as a sum of inclusion–projection composites. The maps on
relative Jacquet modules give a second resolution, as is seen on
coinvariant classes. The two twisted traces are sums of the corresponding
diagonal traces. Each ambient diagonal intertwiner is either zero or an
isomorphism by irreducibility. Its diagonal on the quotient is respectively
zero or the induced Jacquet intertwiner, so each term satisfies the test
identity.

For a general admissible finite-length representation, the twisting
isomorphism preserves the socle and induces a twisting isomorphism on the
quotient. The relative Jacquet functor takes the socle sequence to a short
exact sequence and takes the twisting maps to compatible maps on it.
Additivity gives the trace on the socle plus the trace on the quotient on
both sides. The semisimple argument applies to the socle, and induction on
the kernel of the surjection from the original representation applies to
the quotient. Admissibility and finite length on the Jacquet quotient
follow from the functor comparisons.

This extends the socle argument in `TwistedCharacter.Devissage` to both
traces at once, for the finite-length trace realization in Rogawski (1988),
Proposition 7.1.
