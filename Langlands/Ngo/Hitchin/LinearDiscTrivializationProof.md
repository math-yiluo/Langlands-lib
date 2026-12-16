# Trivializing a linear coefficient scheme over a formal disc

`Langlands.Ngo.Hitchin.linearDiscTrivialization` proves
`LinearDiscTrivializationStatement` from `Langlands.Ngo.Hitchin.JetInterpolation`.
It supplies the local coordinates used to describe jets in the setting of
Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), proof of Proposition 5.7.2, p. 103. The argument here
derives the existence of coordinates from `LinearStructure` and local freeness.
Surjectivity of simultaneous jet evaluation is a separate assertion.

Write $R=K[[z]]$, $D=\operatorname{Spec} R$, $d=\delta.\mathrm{toCurve}:D\to X$
and $J=\sum_{i:\iota}\mathrm{Fin}(r_i)$, the disjoint union of the basis index sets.
The goal is an isomorphism over $D$ from $C\times_X D$ to
$\operatorname{Spec} R[x_j\mid j\in J]$.

## Free frames on the disc

`LinearDisc.freeOnLocal` works for a map from the spectrum of any local ring.
For each $E_i$ choose a member $U$ of its free cover containing the image of
the closed point. Every point of $D$ specializes to the closed point, so
$d$ factors through $U$. Reindex the free chart, transport it from the site
of opens over $U$ to the open subscheme, and use the comparison of restriction
with pullback. Pulling this isomorphism back along the factorization gives a
free frame for $d^*E_i$ of the prescribed rank. The choice of $U$ can depend
on $i$, so no finiteness condition on $\iota$ is needed.

## Coordinates on arbitrary test schemes

For $T\to D$, `frame` pulls a chosen frame to $T$ and identifies the iterated
pullback with the pullback along $T\to X$. Its global sections give `basis`,
indexed by $\mathrm{Fin}(r_i)$. The lemma `basis_apply` identifies each basis
vector with the image under `PulledSection.map` of the original vector on $D$.

For $g:T'\to T$ over $D$, `mapLinear` shows that the section map is semilinear
for $g^*:\Gamma(T,\mathcal O_T)\to\Gamma(T',\mathcal O_{T'})$. The lemma
`map_comp` proves compatibility with composition by applying `compHom_assoc`
to the twice pulled section and using `sectionPullback_comp`. Consequently
the section map takes basis vectors to basis vectors. Applying
`repr_semilinear_basis` yields `basis_natural`, which says that each coordinate
transforms by $g^*$.

The adjunction `Over.mapPullbackAdj` and `LinearStructure.equiv` identify
$T$-points of $C\times_X D$ over $D$ with families of pulled sections.
Taking the coordinates just constructed and uncurrying gives `pointEquiv`,

$$
\operatorname{Hom}_D(T,C\times_X D)\simeq
\bigl(J\to\Gamma(T,\mathcal O_T)\bigr).
$$

`pointEquiv_natural` combines naturality of the adjunction, the given
`LinearStructure.natural`, and `basis_natural`.

## The isomorphism over the disc

`affineEquiv` expresses the same coordinate description for affine space over
$D$. In `isoOfCoordinates`, the coordinates of the identity of $C\times_X D$
define a morphism to affine space over $D$. By naturality, postcomposition
with it gives the coordinate bijection on every test scheme. Yoneda therefore
makes it an isomorphism in `Over D`. Finally `AffineSpace.SpecIso` identifies
the affine space with the indicated polynomial spectrum. Its compatibility
with the base projection, `AffineSpace.SpecIso_inv_over`, together with the
over-category morphism equation proves the `over` field of `DiscTrivialization`.
