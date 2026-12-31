# Separating the ordinary rotation eigenvalues

For a twisted rotation with simple spectrum, squaring can identify two opposite eigenvalues. The following internal calculation gives a replacement for the square on the compact torus. It is motivated by the rational operator $(x+cI)(x^{-1}+cI)^{-1}$ on the standard module.

`IsRotationPerturbation u c v` fixes the distinguished plane pointwise in the output and specifies the ordinary multipliers by the equations
$$
v_i(\bar u_i+c)=u_i+c.
$$
These equations have circle solutions for every real $c$. Use the quotient when the denominator is nonzero and one when both sides vanish.

`eventually_regular_rotationPerturbation` proves that all sufficiently small nonzero real $c$ admit such a $v$ whose ordinary denominator is nonzero after the indicated reindexing. The relevant input eigenvalues are the ordinary multipliers, their inverses and $1$. All are distinct and none is $-1$ by simplicity. For two of them $z,w$ the difference
$$
(z+c)(\bar w+c)-(w+c)(\bar z+c)
$$
is affine in $c$. If its constant term is nonzero, use continuity. Otherwise its linear coefficient must be nonzero since at $c=1$ the difference is $(z-w)(\bar z+1)(\bar w+1)$. Intersect these punctured neighborhoods over the finitely many pairs. Conjugating the multiplier equation treats the inverse coordinates. Equality of two trace coordinates would force equality or inversion of the two multipliers, so the ordinary Vandermonde determinant is nonzero. This calculation only concerns the torus coordinates.
