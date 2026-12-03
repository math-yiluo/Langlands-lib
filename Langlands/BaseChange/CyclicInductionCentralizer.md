# The common centralizer in cyclic automorphic induction

For a finite extension `E/F`, `restrictionEmbedding b m` views `GL_m(E)` as a
subgroup of `GL_{md}(F)` using the basis `b`. The determinant of this embedding
is the norm of the determinant over `E`. The centralizer of a matrix with
separable characteristic polynomial after restriction is already the image of
its centralizer over `E`. Consequently a character of `Fˣ` with kernel the norm
subgroup gives a trivial determinant weight on the common centralizer.
`CyclicInductionCentralizerStatement` packages these three comparisons, and
`cyclicInductionCentralizer` combines the Lean proofs below.

`det_restrictionMatrixAlgHom` applies the matrix identity `Matrix.det_det` to
the homomorphism that sends a field element to its multiplication matrix.
Simultaneous reindexing preserves the determinant. The norm is the determinant
of the multiplication matrix, so passing to units yields
`determinant_restrictionEmbedding`. The multiplication matrix map is injective,
as are block composition and reindexing.

For `glCentralizer_map_restrictionEmbedding`, separability identifies the
commutant with the algebra obtained by adjoining a root of the characteristic
polynomial, by `regularMatrixCentralizerAlgebra`. Each commuting matrix is
therefore a polynomial over `F` evaluated at the restricted matrix. The same
polynomial evaluated before restriction is an antecedent. Its determinant is
nonzero because the determinant after restriction is its norm and the latter
is nonzero. Faithfulness of restriction reflects commutation. The resulting
map of centralizers is surjective, and the determinant comparison puts each
determinant in the norm subgroup, giving
`kappa_det_eq_one_of_mem_centralizer_restrictionEmbedding`.

These algebraic identities give the centralizer and determinant character used
in Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires* (1991), II.1–II.2, pp. 856–857, and in Henniart–Herb, *Automorphic
induction for GL(n)* (1995), §§3.1 and 3.4, pp. 139–141. The argument works at
independent field universes and uses no ramification hypothesis.
