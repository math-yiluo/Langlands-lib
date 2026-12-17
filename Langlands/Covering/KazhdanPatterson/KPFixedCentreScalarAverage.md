# Central averaging and orbital transfer

For a proper normed field $F$, `HasCompactScalarOrbitSupport x f` means that
$(q,a)\mapsto f(a\,q^{-1}xq)$ has compact support on the product of the left
centralizer quotient and $F^\times$. Here $a$ acts by a scalar matrix and
$q$ in the formula denotes any representative. The condition lets us integrate
in either order even for power pullbacks, for which compact support on the entire
group would be a stronger requirement.

This is a variant of the argument of `KPTraceNonEllipticAverage` and
`KPStarOrbitalAverage` for proper normed fields. `proper_units_pow` proves
properness of the positive power maps on units by embedding a unit and its
inverse as a closed subspace of $F^2$. Each coordinate power tends to infinity
in norm with its input. In positive rank, determinants therefore constrain all
scalars that bring a conjugate into a given compact set to a compact set.
The closed regular semisimple orbit and its homeomorphism with the quotient
then give `proper_scalar_orbit`. When $x^n$ is regular semisimple and $n>0$,
`glCentralizer_pow_of_regular` identifies the two centralizers and the same
argument applies after taking powers. Consequently compact tests and their
power pullbacks have the required joint support in the respective cases.

`HasCompactScalarOrbitSupport.swap_average` applies Fubini to the continuous
integrand multiplied by the continuous scalar character. The measures are finite
on compact sets. `HasScalarOrbitalTransfer.average` integrates the translated
identities of `KPFixedCentreScalarTransfer` with the same scalar measure and
character on both sides, retaining the two weights and the common regular
right-invariant quotient measure. This step leaves the identification of the
covered central average with a scalar average separate.
