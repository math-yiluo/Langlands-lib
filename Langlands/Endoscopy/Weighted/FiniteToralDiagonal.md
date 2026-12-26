# Integral diagonalization from a finite unramified field

This is a derived step for the unit-discriminant case of Halleck-Dubé,
Lemma 16.17(1), pp. 155–156. Write $L$ for the inertia fixed field and
$\Omega$ for the separable closure of $F$.

`LocalLevi.FiniteDiagonalization C y Z` asks for a finite unramified Galois
subfield $E$ of $\Omega$ splitting the pinned torus, and a point of the
Levi over $E$ that diagonalizes $y$ with toral coordinates $Z$ over
$\Omega$. The diagonalizing point may be nonintegral.

`GeometricLie.lift_integral_towerPoint` compares integral points over $E$
and $L$ by their images over $\Omega$. By `FiniteIntegralCosets.integral_iff`,
the model coordinates over $E$ are integral over the base integers.
They remain integral in $\Omega$, and the point is defined over $L$ since
$E\subseteq L$. These two properties characterize the image of the integral
points over $L$ by `UnramifiedUnitLangProof.mem_unramifiedUnit_iff`.

`ToralModel.diagonalization_of_finite` assumes that $Z$ is regular, $y$ is
integral with discriminant of order zero, and $x$ has a diagonalizer $g$
over $L$ with the same coordinates. For a finite diagonalization of $y$,
`Diagonalizes.centralizer` identifies the scheme centralizer at the finite
stage. `compact_le` bounds compact subgroups of the stabilizer of $y$.
`improve_levi` replaces the diagonalizer by an integral one preserving its
image on $y_E$. Lift that point as above. Its action on $y_L$ equals
$g\cdot x_L$ because both have image `C.diagonalVector Z` after extension
to $\Omega$, and scalar extension on Lie vectors is injective.

`ToralModel.integralOrbit_of_finite` applies this to integral vectors in
the geometric class of $x$. Discriminants agree by extension of scalars
and adjoint invariance. It assumes unit discriminant at $x$, a regular
common toral parameter, a diagonalizer $g$ of $x$ over $L$ with integral
target and integral defects $g\sigma(g)^{-1}$, and finite diagonalizations
for all integral vectors in that class. `integralOrbit_of_diagonalization`
then yields the three properties of `RationalLie.IntegralOrbit`.
