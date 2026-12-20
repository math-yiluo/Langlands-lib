# Descent along the character restriction morphism

`Langlands.GroupScheme.affineTorusQuotient` proves the affine criterion for
the auxiliary extension in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §3.9, pp. 51–52.

Work over a nonzero commutative ring \(R\) with an injection \(Q\to X\)
of abelian groups. Write \(D(M)\) for the diagonalizable group of \(M\).
The criterion takes affine group schemes \(H,G\) with \(H\) smooth, and
maps on affine tests
\[
H\xrightarrow{i}G\xrightarrow{p}D(Q),\qquad D(X)\xrightarrow{s}G.
\]
Here \(i\) is injective with image the kernel of \(p\) on every affine
test, and \(p\circ s\) is restriction.

The group algebra identifies the functor of homomorphisms from \(M\) to the
units of each test algebra with the affine point functor of \(D(M)\).
`AffinePointComparison.map` then recovers the three group scheme maps
\(j,q,t\). The point formula for this construction and the point formula
for restriction show that \(t\) followed by \(q\) is the canonical morphism
\(D(X)\to D(Q)\).

Since \(D(Q)\) is affine over the base, it is separated. The kernel of
\(q\) is therefore closed in the affine scheme \(G\), hence affine.
Exactness on its own affine presentation gives a morphism from the kernel
to \(H\) over \(G\). Conversely, testing the composite of \(j\) and \(q\)
on an affine presentation of \(H\) gives the factorization through the
kernel. Injectivity on that same test proves that the map back to \(H\) is
a left inverse. This proves monicity and identifies the image on every
scheme test with the kernel.

Now two points of \(G\) have equal projection exactly when their quotient
lies in the image of \(H\). `QuotientCell.multiplication_isPullback`
therefore identifies the pullback of \(q\) along \(D(X)\to D(Q)\) with the
projection \(D(X)\times_R H\to D(X)\) via multiplication by the lift \(t\).
This projection is a base change of the smooth structure map of \(H\). The
restriction morphism is flat and surjective by injectivity of the character
map, and quasi-compact by affineness. Smoothness descends along this cover,
and surjectivity of the composite gives surjectivity of \(q\) on underlying
spaces. The argument does not require every \(Q\)-character to extend over
its original test ring.
