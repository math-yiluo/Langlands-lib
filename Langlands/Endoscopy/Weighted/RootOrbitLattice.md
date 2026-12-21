# The torus of a signed orbit of embeddings

The symmetric orbit calculation of Kottwitz–Shelstad, *On splitting
invariants and sign conventions in endoscopic transfer*, §3.4, pp. 7–8,
uses the quadratic extension defined by a root and its opposite. Here
we construct a torus over the ground field using that sign action.

Let $L/F$ be a finite extension and $\tau$ an $F$-automorphism. The lattice
`signedLattice` consists of integer functions on the embeddings $i$ of
$L$ in $K$ satisfying $m(i\tau)=-m(i)$. It is a submodule of a finite
free integral module and hence finite free. Galois acts by precomposition
of the function with the inverse permutation of embeddings. For an
involution, `generator` at $i$ is the difference of the unit vectors at
$i$ and $i\tau$. The opposite embedding negates this vector, and Galois
transports it to the corresponding vector at the translated embedding.

`signedAction_smooth` uses the open subgroups fixing the finite fields
$i(L)$. Near any given Galois element each inverse translate of an
embedding is constant. Intersecting the finitely many neighborhoods
proves local constancy of the orbit maps.

`OrbitTorus` records a torus and a Galois-equivariant identification of
its characters over $K$ with the signed lattice. For the separable
closure of $F$, `orbitTorus` supplies this data from the
[absolute character anti-equivalence](../../GroupScheme/Torus/AbsoluteCharacterEquivalenceProof.md).
The construction uses only the finite degree of $L/F$ for smoothness and
finite generation. It needs the involution hypothesis for the signed
vectors.
