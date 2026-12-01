# Weak association under relative Weil restriction

Let \(F \subset K \subset E\) be number fields with \(E/F\) Galois. Assume the
local-to-relative Weil maps satisfy `LocalRelativeWeilMapTowerStatement`.
`IsWeaklyAssociated.restrict_of_arithmeticWeakBaseChange` takes an association
between a representation of \(W_{E/F}\) and a spectral system over \(F\).
Its restriction to \(W_{E/K}\) is weakly associated with any supplied equal-rank
arithmetic weak base change of that spectral system.

Continuity of the restriction is checked first. `IsWeaklyAssociated` uses
the Krull topologies on \(\mathrm{Gal}(E/F)\) and \(\mathrm{Gal}(E/K)\). These
Galois groups are finite, so the Krull topologies are discrete and equal to
`relativeGaloisTopology` (`krullTopology_eq_relativeGaloisTopology`). For that
topology, `restrictionInclusion` is a continuous homomorphism
\(W_{E/K} \to W_{E/F}\). Restriction along a continuous homomorphism preserves
continuity (`FiniteRepresentation.isContinuous_restrict`). The rank is unchanged.

At an included finite place \(w\) of \(K\) above \(v\) of \(F\), the proof
uses a local Weil map at each place of \(E\) above \(w\). The tower statement
gives a compatible map up to conjugation. Uniqueness of geometric Weil
reciprocity and conjugacy of local-to-relative maps extend the comparison to
every map at that place. The completion embedding takes inertia into inertia
and multiplies geometric Weil degree by \(f(w/v)\). The triangular basis of the
unramified representation over \(F_v\) gives diagonal entries at the image of
upstairs Frobenius equal to the \(f(w/v)\)-th powers of the entries at downstairs
Frobenius. Conjugation preserves the resulting Euler polynomial. Finite fibres
of restriction of places carry the cofinite set of comparisons to \(K\).

`IsWeaklyAssociatedIsobaric.restrict_of_weakBaseChange` applies this comparison
to the spectral systems of weak isobaric base change. The two systems for the
downstairs data have equal Euler polynomials on a cofinite set by uniqueness
of the attached isobaric spectra.

The module also proves the converse comparisons.
`IsWeaklyAssociated.isArithmeticWeakBaseChangeOf_of_restrict` assumes that a
representation \(A\) of \(W_{E/F}\) is weakly associated with a spectral system
\(s\) over \(F\) and that its restriction to \(W_{E/K}\) is weakly associated
with a spectral system \(t\) over \(K\) of the same rank. It concludes that \(t\)
is an arithmetic weak base change of \(s\). At almost every place \(v\) of \(F\),
\(s\) is defined and matches \(A\), every place \(w\) of \(K\) above \(v\) is
unramified over \(v\), and \(t\) is defined there and matches the restriction.
The unramified comparison above computes the Euler polynomial of the restriction
at \(w\) from the \(f(w/v)\)-th powers of the eigenvalues of \(s\) at \(v\).
`Eigenvalues.eulerPolynomial_injective` then gives equality of the eigenvalues
of \(t\) at \(w\) with those powers.
`IsWeaklyAssociatedIsobaric.isWeakBaseChangeOf_of_restrict` is the isobaric
form: if \(A\) is weakly associated with isobaric data \(D_F\) over \(F\) and
its restriction with isobaric data \(D_K\) over \(K\), then \(D_K\) is a weak
base change of \(D_F\). The ranks agree because both equal the dimension of
\(A\).

The derivation uses Tate, *Number theoretic background* (1979), §§1.2 and 1.6,
for the intermediate-field inclusion and local Weil maps, and the
residue-degree prescription for weak base change in Arthur–Clozel, *Simple
Algebras, Base Change, and the Advanced Theory of the Trace Formula* (1989),
Chapter III, Definition 1.1.
