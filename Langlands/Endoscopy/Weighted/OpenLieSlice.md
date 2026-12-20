# Local openness with control of the slice parameter

Let \(k\) be a complete nontrivially normed field and \(\rho\) a matrix
representation of a smooth affine group \(G\) over \(k\). Let
\(B:k^e\to k^d\) be a matrix and \(t_0\in k^e\). Suppose that
\[
 (\xi,t')\longmapsto d\rho(\xi) B t_0+B t'
\]
is onto. For every open set \(W\) containing \(t_0\),
`OpenLieSlice.exists_open_slice` gives an open neighborhood of \(Bt_0\)
in \(k^d\) whose points are of the form \(\rho(g) B t\) with \(g\)
a \(k\)-point of \(G\) and \(t\in W\).

The argument adapts the point calculations and smooth locus construction
of `Langlands.GroupScheme.Lie.OpenTorusLieSlice`. Controlling the
parameter permits application of a local uniqueness result on a slice.
There is no torus or regularity assumption on this representation.

`parameters` reads the coordinates of a point of the coefficient space
by pulling back the coordinate sections and using the global sections
isomorphism for the spectrum of \(k\). The affine point topology is
induced by evaluation, so these coordinates are continuous. In the
other direction the constant coefficient point varies continuously by
the polynomial algebra description of points of affine space.

Consider the morphism \(f(g,t)=\rho(g)Bt\) in `Lie.AdjointDominance`.
By `isTangentSurjectiveAt_sliceMap` and the tangent criterion for
smoothness, its smooth locus contains \((1,t_0)\). On that locus,
projection to the slice factor followed by `parameters` is continuous
on points. The inverse image of \(W\) is therefore open and contains
the lift of \((1,t_0)\). The smooth open mapping theorem on points over
complete fields shows that its image is open. Pulling this image back
by the constant coefficient point map gives the desired neighborhood.
Projecting a lift to the two factors and computing the coordinates
with `affineCoordinates_sliceMap` supplies \(g\) and \(t\).
