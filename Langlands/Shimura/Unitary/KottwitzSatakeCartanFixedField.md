# Integral diagonalization over the fixed field of a geometric label

Let \(F\) be the algebraic closure of \(\mathbb Q_p\) and \(e(S)\) the
image of the coefficient field \(S\) under its \(\mathbb Q_p\)-algebra
embedding \(e\). Throughout, the acting group is
\(\mathrm{Gal}(F/e(S))\): the \(\mathbb Q_p\)-algebra automorphisms of
\(F\) that fix \(e(S)\) pointwise (`e.fieldRange.fixingSubgroup` in
Lean). All label orbits, all label transports, and the definition of
`IsCompatibleAtLabel` use this group only.

The stabilizer `labelStabilizer` of a geometric label is the subgroup
of \(\mathrm{Gal}(F/e(S))\) fixing that label. The matrix at the label
in an equivariant tuple has entries in the stabilizer's fixed field.
The geometric valuation restricts to that field. Integral
diagonalizers over the fixed field are themselves fixed by the
stabilizer. Hence the transport of each diagonalizer by an element of
\(\mathrm{Gal}(F/e(S))\) depends only on the destination label.

The proof uses `galoisCMEmbeddingPerm_conjugate` from
`KottwitzIwasawaLabelFields` to commute complex conjugation of labels
with the Galois permutations.
Suppose some \(\gamma \in \mathrm{Gal}(F/e(S))\) takes the label to its
conjugate. Then \(\gamma\) normalizes the label stabilizer, and
\(\gamma^2\) belongs to the stabilizer: \(\gamma^2\) fixes \(e(S)\)
pointwise because \(\gamma\) does, and it fixes the label because the
permutation commutes with conjugation. The requirement that
\(\gamma\) fix \(e(S)\) is essential here. An automorphism of \(F\)
that does not fix \(e(S)\) pointwise can take the label to its
conjugate while its square lies outside the stabilizer. So \(\gamma\)
restricts to a valuation-preserving involution of the fixed field.
The similitude relation at the two labels becomes the
antidiagonal similitude relation for this involution, so
`AntidiagonalCartan.antidiagonalCartan` gives integral isometries on
the left and right. Their transports to the conjugate label are their
inverse transposes with both indices reversed.

If no element of \(\mathrm{Gal}(F/e(S))\) takes the label to its
conjugate, so that the conjugate label lies in a distinct
\(\mathrm{Gal}(F/e(S))\)-orbit, ordinary integral
row and column operations suffice over the fixed field. The proof
uses the pivot and clearing operations of `Langlands.GeneralLinear.Cartan`.
After clearing the last row and column, the induction applies to the
invertible upper-left block and the last pivot forms a diagonal block
of size one. This part uses the valuation to choose integral operations.
