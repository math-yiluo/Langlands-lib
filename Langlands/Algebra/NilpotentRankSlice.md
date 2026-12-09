# A transverse slice to a nilpotent rank stratum

In a finite-dimensional Hausdorff topological real Lie algebra, fix an element \(x\),
a complement \(P\) to \(\ker\operatorname{ad}x\), and a complement
\(W\) to \(\operatorname{im}\operatorname{ad}x\).
`adjointNormalTransverseMap` sends \((p,w)\) to \([y,p]+w\). It is invertible
at \(y=x\), hence on a neighborhood of \(x\). There the adjoint rank is
at least its value at \(x\), since the map restricts injectively to \(P\).
At equal rank its image on \(P\) is the full adjoint image at \(y\),
which therefore remains complementary to \(W\).
`adjointNilpotentRankSet r` is the closed locus of adjoint-nilpotent
points whose adjoint rank is at most \(r\). The rank bound is closed by
the neighborhood inequality and the cone is closed by Cayley–Hamilton,
which gives a common nilpotence exponent.

For a Lie algebra with nondegenerate Killing form and a transverse
Euler complement as in `NilpotentNormalEuler`, take \(y=x+w\) in
this neighborhood. If \(y\) is adjoint-nilpotent and has rank at most
the rank at \(x\), then \(y-\frac12[h,y]\) lies in its adjoint image.
The same vector is the value of the normal Euler dilation on \(w\)
and hence lies in \(W\). Complementarity and injectivity of the
positive-weight dilation force \(w=0\).

This rank argument isolates the orbit stratum in a transverse coordinate
for the nilpotent support calculation of Nolan R. Wallach,
*Real Reductive Groups I*, §8.3.7.
