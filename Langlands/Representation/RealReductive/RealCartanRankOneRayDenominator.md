# Normalizing the denominators at a rank-one wall

`rankOneRayPoint` evaluates the translated exponential at $z+tX$, with
$z$ in the common root kernel. `IsRankOneRayDenominator` requires smoothness
in both coordinates and a square equal to a fixed nonzero complex multiple
of the group Weyl discriminant. The multiple can differ between the rays.

For a real root triple at a rank-one wall, `exists_rankOneRayDiscriminant`
applies `exists_cayley_discriminant` to $U=-(E+F)/2$. The group base point
fixes $U$, which commutes with the common kernel. Its bracket interchanges
$H$ and $E-F$. Hence the split and compact discriminants are respectively
$W(z,t^2)$ and $W(z,-t^2)$ for a single smooth function $W$.

Assume the split denominator $A$ vanishes along the wall and has nonzero
normal derivative at the origin. `exists_rankOneRayMultiplier` gives a smooth
$M$ with $M(0,0)=1$ such that near the origin for $t\ne 0$,

$$ M(z,t^2)A(z,t)=t\partial_t A(0,0),\qquad
   M(z,-t^2)B(z,t)=t\partial_t B(0,0). $$

The compact derivative is also nonzero. The proof first obtains vanishing
of $B$ from the square identities. Smooth division by the last coordinate
uses `GMFamily.smooth_factor_hyperplanes`, and the quotients at the origin
are the first derivatives. Applying `exists_common_quadratic_factor` from
`CayleyQuadraticFactor` to the quotients gives a common local factor $D$
up to a constant on the second axis. The square of the absolute value in
that theorem is the ordinary square. Continuity determines both constants
at the origin. A smooth cutoff extends $D(0,0)/D(z,q)$ from a neighborhood
where its denominator does not vanish. This gives the multiplier above.
