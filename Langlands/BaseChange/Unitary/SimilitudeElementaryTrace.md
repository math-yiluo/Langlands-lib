# Elementary traces and unramified principal series for local similitudes

For a positive elementary parameter the diagonal units are constant on
its Levi blocks, so `centralLevi` gives the element of the centre of the
actual block-diagonal Levi. That Levi normalizes the actual upper block
radical. The two trace statements use the elementary tests from
`SimilitudeElementaryFunctions` with the ambient hyperspecial subgroup
of volume one. On the Jacquet side, averaging over the Levi intersection
gives that intersection volume one, as implemented by restricting the
operators to its fixed vectors in the unnormalized coinvariant module.
The twisted operator first acts by the descended cyclic intertwiner
and then by the upper parameter. `IsElementaryTraceLevel` identifies the
Levi intersections of the factorized level \(J_L\) and the saturation
level \(K_L\). The twisted operator uses \(J_L\cap M_t(L)\), whose cyclic
stability follows from the hypotheses on \(J_L\) and \(M_t(L)\).
The elementary test itself is saturated by \(K_L\).

The density is the inverse of the radical Haar modulus. The matrix
formula `rootDensity` takes the positive square root of the product of
\(\lvert t_j/t_i\rvert\) over \(i<j\) in the coefficient fields, using each
field's residue-normalized absolute value. The upper entry scales by
\(t_i/t_j\) under conjugation by \(t\), and its reciprocal contributes to
the density. Entries within a Levi block
have ratio one. The paired entries under the adjoint, and the
anti-invariant line for a fixed entry, give half the determinant
exponent of the full quadratic coefficient product. This is the
root-space factor \(q^{2\langle \tau,\rho\rangle}\), with multiplicities,
over the base field. The upper formula uses the corresponding upper
parameter and the product over field factors. For a field extension of
degree \(l\) the upper residue cardinality is \(q^l\).

The two detection statements use an irreducible admissible
representation. Their level hypothesis is stated in the coordinates of
the model: the Levi part of the level, its intersection with the
block-diagonal Levi, contains a conjugate, by an element of that Levi,
of the standard Iwahori subgroup `leviIwahori` of the Levi from
`SimilitudeIwahori` (block-diagonal elements of the hyperspecial level
whose entries below the diagonal lie in the maximal ideal of every
coefficient factor). The levels of the Levi that are parahoric for the
integral structure of the model are examples, among them the Levi part
of the hyperspecial level itself (`leviIwahori_le_K`). The hypothesis
asks for containment, not equality: vectors fixed by the Levi part of
the level are then fixed by the conjugated Iwahori subgroup. A nonzero
elementary trace implies the representation is a subquotient of
normalized smooth induction from the actual upper Borel. The inducing character is inflated from an
unramified torus character and multiplied by the positive half-modulus.
The torus character is trivial on its intersection with the hyperspecial.

J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement
de base stable*, Duke Math. J. **61** (1990), §3, Propositions 4–5 and their
twisted forms, printed pp. 522–523. `labesse-1990-fonctions-elementaires`,
SHA-256 `ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`.
W. Casselman, *Characters and Jacquet modules*, Math. Ann. **230** (1977),
§5, printed pp. 104–105. `casselman-1977-characters-and-jacquet-modules`,
SHA-256 `281d6e9f98c1b161bb4b357646bdca21aa51dbf076ff4c4d17ecd112f3ccaa49`.
