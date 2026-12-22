# Character values and geometric torus tangents

Let $\Omega$ be the separable closure of $F$ and let $T$ be affine and
split over $\Omega$. Fix a chart $e$ from the character lattice of a
based datum to the geometric characters of $T$. For an additive assignment
$X$ of values in $\Omega$, `toralCoordinate.lift` gives a tangent vector
of $T$ with coefficients in $\Omega$. Its value on $e(\chi)$ is $X(\chi)$
by `lift_apply`. The construction is $\Omega$-linear.

The split torus equivalence `Ngo.toralTangent` realizes the homomorphism
on the symmetric algebra determined by $X\circ e^{-1}$. Transporting the
result across Lie base change gives the desired vector. Character
evaluations determine this vector uniquely. Products of kernel points
add the linear terms of their character values, since their constant
terms are one. Scaling the dual number parameter scales the linear term.
These two identities prove linearity using uniqueness.

`untwist` evaluates a character after acting on the vector by $\sigma^{-1}$.
The result is $\sigma^{-1}$ applied to the value of the conjugate character
on the original vector. This follows by applying the coefficient map on
dual numbers to the Galois transformation law for characters. Thus if
$X(e^{-1}\sigma e(\chi))=\sigma X(\chi)$ for every $\chi$, the inverse
automorphism fixes the vector by uniqueness, and so does $\sigma$.
`lift_fixed` proves this implication for each individual automorphism,
allowing its use for subgroups of the absolute Galois group.
