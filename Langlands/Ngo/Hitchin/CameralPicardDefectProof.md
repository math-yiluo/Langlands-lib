# Dimension of the product of the local Picard kernels

`cameralPicardDefect` proves `CameralPicardDefectStatement` by taking the
dimension conclusion of `cameralPicardDefectAndSmooth`. The stronger
theorem also exhibits a smooth group representing the stack kernel.
Both results require the two geometric hypotheses `CameralPicardDiscs`
and `HasPicardDiscProduct` on the given homomorphism. The argument
implements the local dimension calculation of Ngô §§3.7–3.8 and its
use in §§4.9.1–4.9.4.

## Local factors

`PicardDisc.local_dimension` applies `Local.cameralPicard` to the
comparison with the original fixed Weil functor. The normalized generic
algebra comparison is bijective. Hence the normalized comparison is an
isomorphism over \(\Omega((t))\). The Lie colength formula holds for
the specified realization of the normalized fixed Weil group, so the
equality of homomorphisms in `IsCameralDiscMap` identifies the Lie
colength of the actual map with the local Lie defect dimension.

`PicardDisc.kernel_exists` uses `Loop.Jets.exists_positiveQuotient` for
this generically invertible map. The finite jet quotient provides a
smooth affine commutative group of dimension equal to the Lie colength.
As in `Loop.picardKernel`, the positive quotient gives a kernel
presentation via injectivity of the Grassmannian under injective
maps of test algebras, local representatives and descent of loop classes.
Keeping the smoothness of this particular quotient also permits a
calculation by tangent spaces.

## The product and the sum

`PicardDisc.product_dimension` identifies the Lie kernel of a finite
product with the product of the Lie kernels via the linear maps induced
by projection. The equivalence on points of a product gives injectivity
on dual-number points. Conversely a family of tangent vectors gives a
dual-number point of the product, and its reduction is the identity
because every projection of its reduction is the identity. Thus the
map is bijective. Smoothness and affineness pass to the product, so
`Lie.topologicalKrullDim_eq_finrank_kernel` and the finite product
formula for vector-space dimensions give the dimension sum, including
the empty product.

`cameralDiscriminantSum` gives a finite set \(S\) of all geometric
points outside the regular semisimple open. On \(S\) choose exactly
the arcs and formal discs of `CameralPicardDiscs`. Extend the arc
choice to the other points by the existence assertion of the sum
theorem. Its conclusion for this family identifies `cameralDelta`
with the sum of the local Lie dimensions on \(S\). For each point
of \(S\), the local calculation gives a smooth affine kernel for the
pullback of the specified global map. Finally `PicardDisc.product_result`
applies the assumed product comparison to these factors, transports
dimension and smoothness across the resulting isomorphism, and uses
the same representation to witness both conclusions.
