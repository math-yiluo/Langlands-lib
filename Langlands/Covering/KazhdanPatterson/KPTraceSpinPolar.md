# Spin polar coordinates on the positive determinant subgroup

`RealSpinCover` equips a real triangular lift with a surjective central
covering projection and a continuous injective homomorphism $j$ from the
compact spin group. We require that $j$ project to the usual rotation and
that its image contain the kernel. These are hypotheses on a real cover.

The preimage of positive determinant is an open subgroup containing the
positive triangular lifts and $j(\mathrm{Spin})$. Every element projecting
to a rotation is in the image of $j$, by surjectivity of the spin projection
and the kernel hypothesis. In the Iwasawa decomposition of an element of
positive determinant, removing the positive triangular lift leaves an
element projecting to an orthogonal matrix with positive determinant. Its
determinant squares to one, so it is a rotation. This proves the required
triangular times spin factorization.

On this subgroup `spin` takes the inverse of $j$ on the lifted polar factor.
Its values outside the subgroup are unspecified. The spin coordinate on
the subgroup projects to the ordinary polar rotation. It respects left and
right spin multiplication by equivariance of `polarLift`. For a Hausdorff
cover, compactness of the spin group gives continuity of this inverse on
the image. On each triangular slice the coordinate equals one at the
diagonal and gives the continuous spin lift used by `IsSpinTriangular`.
Thus the Iwasawa integration chart and the polar coordinate used in the
singular frame comparison are available for the same class of covers.
