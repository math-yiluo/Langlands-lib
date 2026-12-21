# A connected rational chart for the symplectic matrix group

In `Langlands.Endoscopy.SplitBC.Symplectic`, `realization K n` is a
`CoTempered.RationalRealization` for `SplitBC.points .sp n K.Carrier`.
Here `K` is a finite extension of $\mathbf Q_p$ with its canonical local
field topology. There is no restriction on the prime or on the natural
number $n$. In particular the construction includes the trivial group
in rank zero. This is the underlying connected chart. It does not by
itself identify the parabolic system.

## Chart and representation

Over a field $F$, `chart F n` uses `SymplecticMatrix.groupScheme` on
`Fin n` and the diagonal torus on the hyperbolic pairs. Connected
reductivity is `SymplecticMatrix.isConnectedReductive`. The maximality
of this split torus among all tori gives maximal splitness.
`weights F n d` records the exponents $d_i$ on the first vector of each
pair, with indices starting at zero. `generic` proves genericity for
$d_i=n-i$. Indeed, every root is the difference of two weights of the
standard module by `exists_coord_of_mem_roots`. A root is nonzero, so
the indices differ. The exponents $\pm(n-i)$ of the signed indices are
pairwise distinct.

`order` puts the first vectors in increasing order and the paired
vectors in reverse order. `embedding` is the defining homomorphism
followed by this change of indices on the general linear group scheme.
The inclusion is monic and reindexing is an isomorphism. The closed
immersion criterion `HomImage.isClosedSubgroup_of_mono` therefore gives
`closed` for this smooth connected affine source.

## Topological comparison

`submatrix_embedding` evaluates the matrix at the identity test scheme
and reads it back in hyperbolic pairs. The result is the original
symplectic matrix after $\Gamma(\operatorname{Spec} F)\simeq F$.
By `SplitBC.blockForm`, changing order takes the antidiagonal form to
the negative of Mathlib's symplectic matrix, which defines the same
isometry group. `mem_range` applies this criterion in both directions.
For surjectivity it lifts the matrix of a concrete point through the
inverse scalar isomorphism and the scheme's point equivalence. Matrix
equality follows by injectivity of the simultaneous reindexing.

`equiv` works over any characteristic-zero topological field, requiring
only continuity of the ring operations. It composes the closed subgroup
homeomorphism on rational points with the restriction of
`GeneralLinear.rationalPointsMatrixHomeomorph`. Thus the topology from
regular function evaluation agrees with the given subgroup topology
inside matrix units. `equiv_val` identifies the resulting map into the
general linear group with evaluation of `embedding`.

## Origin

The matrix convention and choice of diagonal torus are those of Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§1.1–1.2
pp. 16–17 and Appendix A.3 p. 140, with the connected group as in
Appendix C.1 pp. 165–166 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The specific integral cocharacter and comparison of the two Lean
point models are internal constructions from the results above.
