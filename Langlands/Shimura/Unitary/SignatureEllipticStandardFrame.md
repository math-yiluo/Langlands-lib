# Signature-unitary eigenframes of elliptic similitudes

Let \(J\) be the signature matrix with its positive entries first. Suppose \(J\)
has at most one negative entry and a semisimple matrix \(g\) is a \(J\)-similitude
with nonzero real multiplier \(c\). If every root of its characteristic
polynomial has squared norm \(c\), the theorem
`signatureEllipticStandardFrame` gives a signature-unitary matrix \(U\) and a
diagonal \(d\) such that \(gU=U\operatorname{diag}(d)\) and every \(d_i\) has
squared norm \(c\).

The proof starts with the signed orthonormal eigenbasis from
`SignatureEllipticEigenbasis`. When \(J\) has no negative entries, the signed
squared length of each column is positive. When \(J\) has one negative entry, the inverse frame
carries its negative coordinate vector to a vector of negative squared length
for the frame's Gram matrix. At least one column therefore has negative squared
length. The bound on pairs of orthogonal nonpositive vectors from
`SignatureSimilitudeFrame` ensures that this column is unique.

A column permutation moves the negative column to the negative coordinate of
\(J\). Its permutation matrix reindexes both the diagonal of eigenvalues and
the diagonal Gram matrix. The resulting Gram matrix is \(J\), which gives the
signature-unitary condition.
