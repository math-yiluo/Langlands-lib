# The covered unit function on a finite-order centralizer

If \(u^{p^j}\) tends to one and \(p\) is coprime to the kernel exponent \(n\),
any lift of \(u\) commutes with lifts of its centralizer. The centralizer
commutator character has open kernel. Its value on the \(n\)-th power of \(u\)
is one, and membership in the open kernel is preserved and reflected by that
power map. Consequently the power lift of \(su\) factors into the two power
lifts when \(s\) commutes with \(u\).

`kpTwistedStarCoefficient` packages the determinant correction and the sign
in the corrected star map. For \(s\) integral and \(x\) centralizing \(s^n\),
`kpCoveredIntegralUnitFunction_star_mul_of_centralizer` evaluates the covered
integral test on the conjugated star lift. Conjugation of the power lift of
\(s\) contributes the centralizer commutator character. The conjugated power
lift of \(u\) lies over an integral element exactly when \(x^{-1}ux\) is
integral. In that case the two power lifts are split lifts after removing the
commutator coefficient, and the test evaluates the inverse coefficient
character on the two remaining central factors.

This is the covered integrand calculation before the explicit description of
the commutator character in Kazhdan and Patterson, *Towards a generalized
Shimura correspondence* (1986), proof of Theorem 5.2, p. 212.
