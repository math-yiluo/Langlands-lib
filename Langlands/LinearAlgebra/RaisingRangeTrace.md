# Trace on the image of a raising operator

Let \(A,H\) act on a finite-dimensional vector space \(V\) over a field and
be skew for a nondegenerate bilinear form \(\beta\).
`raisingRangeForm` gives the form \(\omega(Ax,y)=\beta(x,y)\) on
\(\operatorname{im}A\). Lean constructs it using a linear section of the
range factorization and proves the displayed formula using skewness.
Skewness and nondegeneracy of \(\beta\) imply nondegeneracy of \(\omega\).

If \([H,A]=cA\), the image is \(H\)-stable, and
\(\omega(Hx,y)+\omega(x,Hy)=c\omega(x,y)\) on this image.
The duality furnished by \(\omega\) identifies the restriction of \(H\)
with the transpose of \(c\,1-H\) on the dual. Invariance of trace under
conjugacy and transpose yields twice the restriction trace as \(c\)
times the dimension of \(\operatorname{im}A\).

For an \(\mathfrak{sl}_2\) triple in a real reductive Lie algebra, apply
the identity on the semisimple derived algebra with its Killing form
and \(c=2\). The adjoint action kills the center, so the raising image
on the derived algebra is the full orbit tangent space. This computes
its trace contribution to the Euler weight in Nolan R. Wallach,
*Real Reductive Groups I*, §§8.3.6–8.3.7.
