# Recovering a lattice from a frame

`latticeComparison` proves `LatticeComparisonStatement` over every
commutative base ring. It extends the general linear lattice description
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
**111** (2010), §3.1, p. 39, to arbitrary commutative test algebras.
The key input is the affine equivalence of general linear torsors and
finite projective modules of constant stalk rank, with its action on
sections and its compatibility with pullback.

## The image of the module

For a rank-$r$ projective module $P$ over $D=A[[t]]$ put $K=A((t))$.
A frame $x$ is an isomorphism $K^r\to K\otimes_D P$. Map $m\in P$ to
$x^{-1}(1\otimes m)$. This map is injective by flatness of $P$ and the
injection $D\to K$. Its image is therefore finite projective. It spans
$K^r$, since the inverse frame itself witnesses scalar extension and the
pure tensors $1\otimes m$ generate the tensor product over $K$.

In the reverse direction the lattice gives a projective module of the
required stalk rank by `latticeFrame`. Its canonical frame is the inverse
of the localized inclusion. The resulting map on the disc module is
just the inclusion, so its image recovers the lattice. The linear
isomorphism from $P$ onto the image of $m\mapsto x^{-1}(1\otimes m)$
carries $x$ to this canonical frame. To check this, `mapFrame_iff` tests
the two inverse frames on the generating tensors. The same calculation
shows that a linear isomorphism carrying one frame to another preserves
the image lattice.

## Passage to torsor classes

Use the affine frame functor on the disc. The base change isomorphism for
$\mathrm{GL}_r$ changes its structure group to the group pulled back from
the base disc. The equivalence on sections turns the module frame into the
punctured-disc section. A framed isomorphism, after undoing the change of
group, comes from a module isomorphism by fullness. It preserves the module
frames by the comparison on sections. This proves injectivity on lattices.
Conversely, essential surjectivity supplies a module and an isomorphism to
any given torsor after changing the group. Pull the section back through
this isomorphism and use the image lattice calculation to get surjectivity.

## Naturality

For a commuting square of coefficient rings, `column_liftFrame` computes
the inverse of the induced frame on the tensor generators. It first checks
the formula for a standard frame, then uses functoriality under module
isomorphisms and the comparison for iterated extension of scalars. The
result is the coefficient image of the original column. Induction on the
extended module proves equality with the disc span of all such images.

On torsors, `disc_triangle` uses the compatibility of the general linear
group isomorphisms with composition. This identifies the two changes of
group on the pulled-back torsor. The pullback comparison for the affine
frame functor preserves the punctured section by `GLFrame.Transport.point`.
The equality of image lattices now gives naturality on isomorphism classes.

Finally `latticeComparisonOfFrames` applies this naturality to the lattice
corresponding to a given class. For $f:A\to B$ the inverse bijection sends
the pulled-back class to the $B[[t]]$-span of the coefficient images.
This uses no flatness of $f$. Applying `latticeComparisonOfFrames` to
`GLFrame.comparison` supplies the affine equivalence for every rank and
proves `latticeComparison`.
