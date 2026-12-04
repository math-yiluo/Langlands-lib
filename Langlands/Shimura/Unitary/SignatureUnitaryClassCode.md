# Finite conjugacy data for a semisimple signature similitude

The matrix of the signature form in an eigenbasis of a semisimple
similitude has a nonzero entry only between two eigenvalues
\(\lambda,\mu\) with \(\overline\lambda\mu\) equal to the real
multiplier. An invertible Gram matrix has a nonzero entry in each
column, so the partner \(c/\overline\mu\) of each eigenvalue is
itself an eigenvalue. Two eigenbases for two such matrices with the
same Gram matrix and the same diagonal similitude matrix give a
conjugator in the signature unitary group.

`exists_signatureUnitary_classCode` uses the paired-block normal form
in these eigenvalue coordinates. The Gram form of a reference
similitude fixes the paired blocks. The signs in the self-paired
blocks code the remaining entries, with one Boolean coordinate for
each basis position. Matching codes give identical normalized Gram
matrices, and the change between the normalized eigenbases gives the
unitary conjugator.
