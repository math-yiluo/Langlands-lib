# A rank-two spherical test for two varying Hecke scalars

The direct comparison in Y. Z. Flicker, *Automorphic forms on covering groups of
GL(2)*, §4.1 (2), §4.2 Lemmas 1 and 2, pp. 166–170, has a discrete sum and an
integral on lines. The two parameters on each unitary line have opposite
varying phases. Thus their sum, up to normalization, has the form
$d\cos(\omega s+\theta)$ with $d$ complex and $d\omega\ne0$, and their product
is constant on that line. The source fixes a central character. The following
internal variant of the test used to study this comparison allows the second
scalar to vary from line to line. It only uses the two scalar functions and
their adjoints.

## Coordinate and test

For target values $a,b\in\mathbb C$ of the two generators and a positive scale
$M$, `kpHeckeDistance` is the real coordinate

$$
 D(z,w)=\frac{|z-a|^2+|w-b|^2}{M}.
$$

Its zero set consists of the target pair, and an upper bound $M$ on the
numerator puts the coordinate in $[0,1]$. For a real polynomial $Q$ and
two elements $U,V$ of a complex algebra with a star operation,
`kpHeckeDistanceTest` evaluates $Q$ on

$$
 M^{-1}\big((U-a)(U^*-\bar a)+(V-b)(V^*-\bar b)\big).
$$

`kpHeckeDistanceTest_eval` commutes an algebra character through polynomial
evaluation. If the character takes the two starred elements to the conjugate
values, the two products become squared absolute values and the result is
$Q(D(\chi(U),\chi(V)))$. This uses no star law away from those two elements.

## Majorant

`kpHeckeDistance_countable` proves that every fibre of
$D(d\cos(\omega s+\theta),w)$ is countable for $d\omega\ne0$. Indeed the
numerator is quadratic in the cosine with leading coefficient $|d|^2$.
Given one solution, subtract its equation and factor the difference. There
are at most two cosine values, each with countable fibre by
`countable_cosine_fibre`. This includes the case $a=0$.

`kpHeckeDistance_bound` assumes summable discrete coefficients, integrable
line densities with summable integrals of their norms, and the discrepancy
identity for every test of the algebra at one place. It also assumes the
stated star identities, the indicated form of the line characters and a
common numerator bound on the lines. Substitution of `kpHeckeDistanceTest`
turns the discrepancy into one for real polynomials, with target coordinate
zero. The line coordinates are measurable and have null fibres. Applying
[`exists_polynomial_majorant_of_lines`](KPSphericalContinuousLines.md) gives
`KPSphericalPolynomialBound`. The discrete coordinate bound, when needed,
is a separate application of `kpHeckeDistance_mem`. This argument assumes
the direct trace identity and supplies no spectral decompositions.

Source `flicker-1980-covering-groups-gl2`, SHA-256
`ae4892286494572ea18a512b802c66f7d83af68c1e3dd603d7283e6e63a35d3b`.
