# Block infinitesimal characters of multiplier-one Harris summands

`HarrisUnitaryBlockInfinitesimalCharacterStatement` identifies the
infinitesimal character in each complex matrix block. The data are an
algebraic coefficient \(\rho\) on a vector space \(W\) over a field
\(L\) with a finite basis \(b\), an actual representation \(P\), a
subspace \(S\) of its compact-finite vectors that is stable under the
complex Lie action, and an equivalence `place` between the real places
and \(\{0,\dots,|I|-1\}\). The basis and `place` give the split
realization `harrisSplitCoefficientRepresentation D C ρ b place` of the
coefficient as a representation of a product of general linear groups,
whose diagonal torus has coordinates indexed by the scalar factor and by
the pairs \((\texttt{place}\ \tau, p)\).

Fix a base of the diagonal root datum in which every simple root is
\(e_{i} - e_{i+1}\) for consecutive increasing indices \(i, i+1\)
in a single matrix block, and let \(\lambda\) be a highest weight of
the split realization for the pinning of this base. If \(P\) has the
dual coefficient's infinitesimal character, then for every real place
\(\tau\) the center of the enveloping algebra of the matrix block of
\(\tau\) acts on \(S\), through the multiplier-one Lie algebra, by the
lower Verma central character at the negatives of the coordinates
\(\lambda(\texttt{place}\ \tau, p)\). The orientation of the base
matters: the lower Verma character is evaluated on a vector killed by
the strictly lower matrix units. For the opposite orientation the
highest weight is a different extreme weight, which in general gives a
different scalar.

A central element of a matrix block commutes with the generators in
that block. It commutes with the generators from the other blocks
because the two Lie actions commute, and this commutation extends to
words in enveloping-algebra generators. This makes its image central
in the product. The common scalar on the dual coefficient and on
the summand can then be computed on the nonzero lower-weight vector
of the dual coefficient using the lower Verma character formula.
