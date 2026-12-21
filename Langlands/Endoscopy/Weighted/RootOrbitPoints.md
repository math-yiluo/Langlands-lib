# Points and cocharacters of a symmetric orbit torus

This module supplies two maps for the [Tate calculation](RootOrbitTate.md)
on the [torus of a signed orbit](RootOrbitLattice.md). They express the
pair of opposite characters and the corresponding cocharacter used in
the symmetric orbit calculation of Kottwitz–Shelstad, *On splitting
invariants and sign conventions in endoscopic transfer*, §3.4, pp. 7–8.

For a torus $S$ with the prescribed lattice over $K$, `OrbitTorus.value`
evaluates a geometric character after base change of the point. Negating
a character inverts its value. Simultaneous Galois translation of the
character and the point acts on its value by the same field automorphism,
by the formula for the inverse conjugate of a point. Hence evaluations on
the signed generators give an equivariant homomorphism `points` into the
[reciprocal tuples](RootOrbitNorm.md).

If $K$ is a separable closure, the torus splits over $K$. By perfectness
of its lattice pairing, evaluation of a signed integer function at an
embedding $i$ defines the cocharacter `axis i`. It pairs with a character
$\chi$ by the value at $i$ of the signed function representing $\chi$.
Opposite embeddings therefore give opposite cocharacters. Moving the
Galois action across the pairing proves `axis_action`. Transitivity on
embeddings supplies an element reversing each such cocharacter in
`exists_reversal`.
