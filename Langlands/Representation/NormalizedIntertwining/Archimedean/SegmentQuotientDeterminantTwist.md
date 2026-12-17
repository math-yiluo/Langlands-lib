# Shifting segment quotients by a determinant character

If $J$ is a segment quotient with starting exponent $a$, twisting it by
$|\det|_F^s$ gives a segment quotient with starting exponent $a+s$. In
particular, the choice $s=-2a-k$ gives a quotient with starting exponent
$-a-k$ for the reflected segment of length $k+1$.

The proof transports the quotient map using
`inducedDeterminantTwistKFinite` on the source and
`blockDeterminantTwistKFinite` on the target. Each equivalence preserves
the compact action. For the Lie action, the two extra scalar terms are
equal because the twist on both spaces is by the same character of the
ambient group. The transported map is surjective, and
`blockDeterminantTwist_irreducibleAdmissible` gives the required property
of its target.
