# Equivariant polynomials with small support

In Mœglin–Waldspurger, vol. 1, I.5.2 (3), p. 123, an invariant
cutoff concentrates a smooth equivariant germ near the chosen
semisimple point. This module implements a version on the reference
vector space of an [elliptic piece](ChamberElliptic.md) and relates the
polynomial lifts there to smooth local data as in I.4.13, pp. 101–102.

Let the reference space be finite dimensional. For a neighborhood $U$
of zero, choose a closed ball inside it and take the dilated bump of
[ChamberBump](ChamberBump.md) with this radius. `invariantBump` takes
the product of its translates by the finite group. The identity factor
bounds the support by the closed ball. All factors equal one on a
common neighborhood of zero, and right multiplication permutes them.
Thus the product is smooth, compactly supported and invariant even
when the action does not preserve the norm.

`compactGerm` multiplies a smooth function transforming by the given
character by this product, retaining its germ and character.
`SmoothLifts C` assumes that for some fixed neighborhood $U$ each
smooth compactly supported function transforming by the character and
supported in $U$ can be realized on the chart rays by an element of
$C$, with the specified weights and coordinates. This is the remaining
local geometric image condition.

`SmoothLifts.polynomial` applies `compactGerm` to the diagonal of a
continuous real multilinear map. On each ray the compact representative
equals the polynomial for all sufficiently small positive radii.
Multilinearity factors out the radius to the power of the degree,
which yields precisely `PolynomialLifts C`.
