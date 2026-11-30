# Twisting operators in relative parabolic normalization

Let \(E\) be a finite extension of \(\mathbf Q_p\) with supplied local-field
topological data. Fix a standard product Levi and a block refinement.
For a complex representation of the coarse Levi,
`relativeJacquetHalfModulusEquiv` identifies its unnormalized relative
Jacquet module with the normalized refined Jacquet module, pulled back
to the flattened Levi and twisted by the positive relative half modulus.
It sends the class of an ambient vector to the class of the same vector.
The proof uses the relative section identity and the formula cancelling
the inverse half modulus on the refined Jacquet quotient.

For a field automorphism over a commutative base ring, an isomorphism of
the coarse representation with its entrywise pullback induces an operator
on the relative Jacquet quotient. If a linear map on the refined quotient
sends the class of every ambient vector to the class of its image by the
same intertwiner, then the quotient comparison commutes with these two
maps. This is checked on representatives, which exhaust the quotient.

For induction, give the base ring a topology and take the supplied
topology of \(E\) to be its module topology. Start with a complex
representation of the fine Levi and its twisting isomorphism \(A\).
Transport the relative induced twisting isomorphism by the ordinary
normalization equivalence, which twists the coefficient by the *inverse*
half modulus before normalized induction. That equivalence leaves
section values unchanged. `NormalizedRelativeInducedSigmaEval` says that
the transformed section at \(\sigma(g)\) equals \(A\) applied to the
original section at \(g\), for every coarse Levi point \(g\). This is
inverse pullback followed by \(A\). The two scalar universes and the
complex carrier universe are independent.

The two normalization conventions are those of Bernstein–Zelevinsky,
*Induced representations of reductive p-adic groups I* (1977), §§1.8
and 2.3 (printed pp. 444, 446). The formulas on sections and
coinvariant representatives are the twisted actions in Rogawski,
*Trace Paley–Wiener theorem in the twisted case* (1988), §3 (printed
p. 218). The comparison here concerns the actual representations and
their operators, not a choice of twisted trace normalization.
