# Scalar extension on cameral covers

The fixed point and root descriptions in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §§2.4–2.5, pp. 33–38, involve the cameral
cover after base change. This module gives a coefficient comparison
for an arbitrary affine test. It generalizes the tensor calculation
for a disc in `Langlands.Ngo.Local.DiscCover`, with the cover algebra
as the first tensor factor as in `Cameral.coverRing`.

Write \(B_k\) for the toral algebra, \(R_k\) for its Weyl invariants,
and \(K/k\) for a field extension. `Cameral.parameterTest` restricts
scalars along a given map from the invariants. `scalarTest` applies
this to \(R_k\to R_K\). For an \(R_K\)-algebra \(A\), `scalarCover`
is the ring map
\[
B_k\otimes_{R_k} A \longrightarrow B_K\otimes_{R_K} A,\qquad
f\otimes s \longmapsto f_K\otimes s .
\]
On pure tensors, extension of coefficients commutes with the Weyl
action by `toralScalarMap_action`. It commutes with a map of tests
since that acts on the second tensor factor. It also commutes with
`transferRing` for a root subdatum since that map preserves both
factors. Additivity extends each identity to the tensor product.

For reduced data with finitely many roots, finite free lattices and
good characteristic for the given base, `scalarCoverEquiv` packages
the bijectivity proof. Interchange the tensor factors to work with
an \(A\)-algebra map. Scalar extension of the toral algebra writes
each element of \(B_K\) as a sum of \(K\)-multiples of images from
\(B_k\). Each coefficient can be moved to \(A\) through \(R_K\),
giving surjectivity. The bases from `toralCoverFree` give equal
finite ranks over \(A\) on both sides, since good characteristic
passes to \(K\). The Orzech property of commutative rings therefore
gives injectivity. The argument allows nonreduced \(A\).
