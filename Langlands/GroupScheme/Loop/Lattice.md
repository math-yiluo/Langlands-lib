# Lattices in Laurent series modules

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.1, printed p. 39, describes the affine Grassmannian by a torsor
on the disc with a trivialization on the puncture. For the general linear
group he identifies the points over the field with lattices. The definitions
here give the corresponding module model over a single disc with chosen
parameter $t$. They extend the coefficient rings beyond the Noetherian
tests in that paragraph. The comparison with framed torsors and the
representability assertion are separate mathematical results.

## The module condition

For a commutative ring $A$ put $R=A[[t]]$ and $S=A((t))$. In the namespace
`Langlands.GroupScheme.Loop`, `Columns r A` is $S^r$, and `DiscSubmodule r A`
is the type of $R$-submodules of $S^r$. `IsLattice L` requires $L$ to be
finite projective over $R$ and to span $S^r$ over $S$. `Lattice r A` is the
subtype satisfying these conditions. This models a vector bundle by a
finite projective module. Inverting $t$ is localization, so the embedding
of $L$ remains injective there, and spanning gives the prescribed punctured
frame. No disc basis is included. The definitions allow nilpotents,
disconnected rings, the zero ring, and $r=0$.

## Bounds and coefficients

In the `Lattice` namespace, `includeDisc` includes $R^r$ in $S^r$ and
`standard` is its image $D$. `HasBounds N L` means $t^N D\subseteq L$ and
$t^N L\subseteq D$. `Bounded` applies this predicate to a lattice. The
finite block of degrees $-N,\ldots,N-1$ is the coordinate model for
$t^{-N}D/t^N D$. `Index` orders the coordinates by degree and then by
column entry. `block` extracts them and `truncate` takes the image of an
$R$-submodule under this $A$-linear map. The scoped instance `coeffTower`
uses the equality of multiplication by a constant series with the
coefficient action. No rank is fixed for the truncated image or quotient.

For $f:A\to B$, `mapColumns` applies $f$ to all coefficients and `extend`
takes the $B[[t]]$-span of the image. This is the image construction for
extension along $A[[t]]\to B[[t]]$. The definitions alone make no claim
about preservation of projectivity under taking this image.
