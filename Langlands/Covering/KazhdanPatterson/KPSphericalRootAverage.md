# Truncation and the finite congruence average

`translatedAverage` inserts a group element on the left in the normalized
congruence average at an integral element $k$ and dominant exponent $b$.
`rootAverage` specializes this insertion to the inverse simple reflection
followed by the corresponding upper transvection.

For a parameter with the prescribed scalar value, the simple-root integrand at
$\kappa(k)t(b)$ is continuous. Indeed, the ratio of two nearby transvections
is integral and remains integral after conjugation by the projected Cartan
representative with the factor $k$. Compatibility of the two splittings and
`t_inv_mul_κ_mul_t_of_antitone` therefore move the difference into the right
integral subgroup. The spherical vector is constant on that coset.

This gives integrability on compact balls and allows termwise integration in
`ballIntegral_rootAverage`. If the truncated difference at the identity
stabilizes at $A$, `eventually_ballDifference_rootAverage` shows that the
truncated difference of the root average stabilizes at $A$ times the original
congruence average with swapped spectral parameter. The derivation applies
`eventually_truncatedRoot` at each of the finitely many representatives and
takes a common threshold. It works for any finite-index level with the chosen
representatives.
