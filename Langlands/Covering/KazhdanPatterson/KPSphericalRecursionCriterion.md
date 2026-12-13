# Comparison by the simple reflection recursion

`HasSphericalRecursion` expresses a sufficient rank-one identity for the
spherical comparison of Kazhdan–Patterson (1986), Proposition 3.6. For a
dominant exponent $b$, a finite index normal level inside its stabilizer,
and a compatible parameter $z$, let $J_w(z)$ be `permAverage`, the normalized
congruence average for $z\mu$ at the permutation $w$. Here $\mu$ is
`latticeModulus`. For an adjacent swap $s=(i,j)$, $i<j$, with
$w^{-1}i<w^{-1}j$ and $X=z(e_i-e_j)$, the identity is
$$
q^{-1}(1-X)J_{sw}(z)+(1-q^{-1})J_w(z)=(1-q^{-1}X)J_w(sz).
$$
This is the simple reflection recursion after clearing its denominator. The
module treats it as a hypothesis on each model.

`permAverage_eq_of_recursion` compares two such models with equal prescribed
central value. Induction on the inversion count of the inverse permutation
starts at the common value $z(b)$. An adjacent descent of the inverse gives
a shorter permutation. Equality at both parameters for that shorter element
allows cancellation in the displayed formula when $X\ne1$.

For $X=1$, `rootPerturb` multiplies the parameter on $a$ by
$\exp(t(a_i-a_j))$. This preserves the scalar restriction and changes $X$
to $\exp(2t)\ne1$ for $t>0$. Each spherical vector evaluation varies
continuously with $t$ since the Iwasawa decomposition used to define it is
independent of the character. The same holds for the finite average, so
uniqueness of the limit at zero gives equality also at the original parameter.

`comparison_of_recursion` applies `eigenvalue_eq_of_perm` when the first
model has power one, both use the same uniformizer of order one, and the
second integral image is compact open. For an input character $\omega$ it
uses $z=\omega/\mu$ and transfers to $z$ times the second half modulus.
