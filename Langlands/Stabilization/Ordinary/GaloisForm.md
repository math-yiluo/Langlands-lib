# Galois and Weil forms of the ordinary elliptic index set

Let `S` be a [global setting](../../Endoscopy/Global/Setting.md) over a
number field. `S.galoisForm` keeps the K-group, the quasi-split twist, the
embeddings of the algebraic closures, and the dual models. Its global and
local groups are the absolute Galois groups with identity projections.
In particular the ramified set of the K-group and admissibility of a set
of places are unchanged.

`S.ofGaloisEellOutside V` is an injection
$$
  \mathcal E_{\mathrm{ell}}(S_{\mathrm{Gal}},V)
    \hookrightarrow \mathcal E_{\mathrm{ell}}(S,V)
$$
between the [ordinary index sets](../../Endoscopy/Global/EllipticData.md).
This is a comparison of the two instances of the indexing construction
in Arthur, *A stable trace formula I*, §4, pp. 57–58. It requires neither
finiteness of the index sets nor admissibility of $V$.

## Construction

`S.ofGalois` is the [pullback](WeilPullback.md) along the global projection
and its local analogues. The localization squares commute by `S.commutes`.
The dual subgroup is unchanged, and the dense global projection preserves
and reflects ellipticity and equivalence. `S.ofGaloisOut` gives the
corresponding isomorphism on the outer automorphism group.

`S.ofGaloisRealization` keeps the realizing group and its local dual models.
Its outer action follows from the Galois condition evaluated on the
image of each element of the Weil subgroup. The proof of
`ofGaloisRealization_isRelevant` transports a witnessing admissible torus
and point in either direction. The only change to the witness is to use
the equality of ambient dual groups. Applying this to an equivalent
representative preserves relevance of a datum. A lift centralizing the
dual group over a Galois inertia element supplies the same matrix over
every Weil inertia element projecting to it.

These facts give the map on classes. Reflection of equivalence gives
injectivity. `ofGaloisEellOutside_enlarge` shows that enlarging the set
of places commutes with the map.

## Reflection of the local and global conditions

`isLocallyConstant_matrix` proves that a continuous homomorphism from
an absolute Galois group to $\mathrm{GL}_n(\mathbb C)$ is locally constant.
Use the open subgroup basis for the Krull topology to find a subgroup
mapping into the ball of radius $1/2$ about the identity for the matrix
operator norm. The repeated squaring argument in
`Langlands.Weil.eq_one_of_small_submonoid` puts that subgroup in the
kernel. Translation gives open fibers.

For a Galois datum choose the continuous section of its subgroup.
If the matrix part of the section agrees at two Galois elements, their
fibers have the same matrices, by multiplication by the inverse section
at the first element and the section at the second. Under
[`DenseInertiaOutside`](EllipticFiniteness.md), each Galois inertia element
outside $V$ has the same section matrix after localization as some
projected Weil inertia element. This proves
`ofGalois_isUnramifiedOutside_iff`.

`toGaloisRealization` works with the two sections of the given Galois
datum and of the realizing group. Density supplies a single Weil element
whose projection agrees with a prescribed Galois element on both section
matrices. The outer action comparison therefore carries back to the
Galois datum. Relevance for this realization is preserved.

For relevance of a class, the given realization may be on an equivalent
representative. `ofGalois_isRelevant_iff` assumes
`S.RealizationTransportStatement` to move it onto the pullback itself.
`ofGalois_isEllipticOutside_iff` combines this hypothesis with density on
inertia. These results concern the image of a given Galois datum. They
do not assert that an arbitrary Weil datum admits a Galois splitting.
