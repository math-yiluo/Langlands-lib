# Standard Iwahori subgroups of the similitude model

For a `SimilitudeModel` `C`, an element `g` of the similitude group `C.G` has a matrix
`C.matrixUnit g` with one invertible \(n\times n\) matrix in each coefficient factor
`C.unitary.B w`. The predicate `IsLowerIwahori` says that in every coefficient factor the
entries strictly below the diagonal have valuation less than one, that is, lie in the
maximal ideal of the valuation ring.

- `iwahori` is the **standard Iwahori subgroup** of `C.G`: the elements of the hyperspecial
  level `C.K` (matrix and inverse integral in every factor, `mem_K_iff_integral`) whose
  matrices satisfy `IsLowerIwahori`. In each factor these are the integral invertible
  matrices that are upper triangular modulo the maximal ideal, the Iwahori subgroup of
  Iwahori and Matsumoto attached to the upper triangular Borel `C.B`.
- `leviIwahori P` is the **standard Iwahori subgroup of the standard Levi** of shape `P`:
  the elements of `C.standardLevi P` that lie in `iwahori`, written as a subgroup of the
  Levi. The definition is the same for every `SimilitudeModel`, so the base and the upper
  similitude groups of an unramified similitude datum use the same construction.

Closure under products (`lowerIwahori_mul`) is the usual estimate on the below-diagonal
entries of a product of integral matrices. Closure under inverses (`lowerIwahori_inv`)
reduces modulo the maximal ideal: the reduction of the matrix is upper triangular and
invertible over the residue field, so its inverse, the reduction of the inverse matrix, is
upper triangular (`Matrix.blockTriangular_inv_of_blockTriangular`).

Relations with the other subgroups of the model:

- `iwahori_le_K` and `leviIwahori_le_K`: the Iwahori subgroups lie in the hyperspecial level
  and in its intersection with the Levi, `C.K.subgroup.comap (C.standardLevi P).subtype`.
- `iwahori_comap_T`: the intersection of `iwahori` with the diagonal torus `C.T` is the
  torus level `C.torusLevel`, since diagonal matrices have no entries below the diagonal.
  `leviIwahori_comap_torus` says the same for `leviIwahori P` and the torus viewed inside the
  Levi through `torus_le_standardLevi`.

The Iwahori factorization of these groups with respect to the upper triangular Borel, and
its use in Jacquet's lemma, follow Casselman's notes; this file contains the definitions
and the relations listed above.

W. Casselman, *Introduction to the theory of admissible representations of p-adic
reductive groups*, draft of 1 May 1995, §1.4 (Iwahori factorization, p. 14) and
Theorem 3.3.3 (p. 35). `casselman-1995-admissible-representations`, SHA-256
`78b921fc6331ad2b75389f37d15bd5ac3399e6cfc2d7555e1a4d666e0d42612a`.
J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement de base
stable*, Duke Math. J. **61** (1990), §3, Proposition 5, printed p. 523, where the
detection of unramified principal series uses parahoric levels.
`labesse-1990-fonctions-elementaires`, SHA-256
`ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`.
