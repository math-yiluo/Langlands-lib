# The Xi comparison on the full minimal-Levi chamber

This internal adapter derives the lower estimate for the actual standard-Levi
Xi on every point of the full minimal-Levi closed chamber. The lower estimate
requires only the supplied structural basis and empty-index Levi Cartan
covering, and the original group, compact and Iwasawa data. It assumes no upper
Xi estimate.

The proof first transfers the original simultaneous standard basis to the
canonical Levi scheme using the inheritance module
`Langlands.BruhatTits.SpecialCompact.StandardLeviBasisInheritance` and its imports. Its minimal-face basis contains a member inside the original
Iwasawa compact's Levi preimage, so the published intrinsic lower Xi estimate
applies to a compatible component. Every ambient dominant cocharacter is
dominant for the intrinsic Levi, since its simple roots are exactly the
selected ambient simple roots. The canonical point equivalence and modulus
comparison identify the intrinsic estimate with the actual standard-Levi Xi
and its minimal half modulus. To evaluate the half-weight on the minimal
Levi, the proof compares the two representatives in the intersection of the
minimal parabolic and the standard Levi through their common ambient point.
The Iwasawa formula with compact factor one then gives the square root of the
resulting modulus value.

A generic compact-extension lemma extends a lower Iwasawa-weight estimate
under compact left multiplication in the parabolic. The Iwasawa half-weight
is bounded on the compact multiplier set, and reverse Xi translations are
uniform on its inverse set. The compact dominant reduction expresses a chamber
point as a dominant uniformizer point between two elements of the compact set.
The uniformizer point commutes with the right compact factor. The inclusion
homomorphism therefore sends the chamber point into the product of the image
of the compact product set and the dominant uniformizer set. Applying the
compact-extension estimate to that product gives the bound on the chamber.

Combining it with the preceding full-minimal-Levi upper extension and the
exact modulus factorization proves `HasRationalXiLeviComparison` from
`RationalXiUpperBoundStatement`. That substantive upper proof
remains an explicit input and is not supplied here; it is `rationalXiUpperBound`
(`RationalXiUpperBoundProof`).
