# Generic globalization for even special orthogonal groups below a degree bound

`EvenOrthogonalGroupScheme.EvenOrthogonalGenericGlobalizationBelow` fixes a
p-adic field \(F\), a local discriminant parameter \(d_u\), and a bound.
It asks for the conclusion of `EvenOrthogonalGenericGlobalizationStatement`
only at ranks \(m\) with \(2m+2\) strictly below the bound. The condition
\(m=0\Rightarrow d_u\notin F^{\times 2}\) still excludes the split binary
torus. The group at the chosen place is the connected matrix group
\(SO_{2m+2}(F,d_u)\).

For an irreducible representation square integrable modulo the center, the
predicate requires a number field with a finite place identified with
\(F\), a global discriminant agreeing locally up to a square, and compact
subgroups special maximal away from that place and integral almost everywhere.
For each admissible choice of central quotient data there is a discrete
automorphic realization with the prescribed local embedding. For every
choice of the cuspidal GL data the same realization admits a generic global
parameter and local embeddings for its GL constituents at the chosen place.
`IsGenericGlobalParameter` includes the dimension sum and matching at the
other finite places, including the ramified discriminant case. The
comparison with a particular local packet at the chosen place is separate.

`evenOrthogonalGenericGlobalizationBelow_of_statement` applies the unrestricted
statement at the given field, rank and discriminant. No further property of
the rank is needed for that implication. A separate lower-degree predicate
allows the local argument to invoke globalization on the residual group
without assuming it for the ambient degree.

The restriction follows the induction in J. Arthur, *The endoscopic
classification of representations: orthogonal and symplectic groups* (2013),
§2.3, (2.3.4), p. 80, and Lemma 2.3.2, p. 84. See §1.2, p. 12, for the
simple elliptic data, and Lemma 6.2.2 and Corollary 6.2.3, pp. 309–317,
for the globalization and genericity argument. The proof here establishes
only the restriction of the globalization statement.
