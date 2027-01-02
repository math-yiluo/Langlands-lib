# Pinned chambers on complete flags of types B and C

For the symplectic and split odd special orthogonal groups use the
splittings of AGIKMS v3 Appendix A.3, pp. 140–141. The upper triangular
Borel and diagonal torus give the complete flag. The representative
in §1.7, pp. 24–25, is used in the comparison of Theorem 1.8.1, p. 27.
Here `bcCompleteLift` takes any signed permutation and realizes its
pinned matrix `bcTits` as a Weyl lift of this flag to itself. The
identification with the pinned product is `bcTits_pinned` in
`ArchimedeanTits`. Since all label fibres are singletons, the
permutation automatically respects order within each fibre.

`bcComplete_chamber` describes its positive directions on the source
split part. An oriented ray lies in the chamber if and only if it is
the normalized ray of an entry weight \(H_{ii}-H_{jj}\) which is a
restricted root and the permutation of the defining basis sends \(i\)
before \(j\). The root condition is essential for isometry groups.

The calculation works for any monomial representative of a complete
flag. Write \(X=g^{-1}Hg\) for the split pullback. Both split matrices
are diagonal. Comparing the \((p(i),i)\) entry in \(Hg=gX\) cancels the
nonzero column coefficient, giving \(X_{ii}=H_{p(i),p(i)}\). Evaluate
at the regular element and use strict increase of the complete labels.
Every restricted root occurs as an entry weight by `root_eq_entryWeight`.

Finally `spComplete_compact` uses the square-one identity for the
symplectic coefficients and conjugate transpose of signed permutation
matrices. The chamber calculation only needed nonzero coefficients.
In the odd orthogonal convention the leading coefficient for a flipped
index has a factor of \(-2\), so the compactness argument is confined
to the symplectic specialization here.
