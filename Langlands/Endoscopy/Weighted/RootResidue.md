# Constant root arguments in the absolute normalization

This is a calculation from the four cases of Mœglin–Waldspurger I.2.2,
pp. 32–33, and the correction in Waldspurger's errata §2. It combines
[the leading term](RootFactorVariation.md) with the
[type three correction](RootFactor.md). Let $z$ be the semisimple norm
value, $a$ the ambient denominator and $b$ the Lie denominator including
the differential scale. For each root orbit the product of the leading
term and the correction equals the character evaluated at
`RootFactor.residualArgument`.

| Case | $z=1$ | $z=-1$ | $z\ne\pm1$ |
| --- | --- | --- | --- |
| ordinary | $b/a$ | $-2/a$ | $(z-1)/a$ |
| squared | $2b/a$ | $2b/a$ | $(z^2-1)/a$ |
| doubled | $2$ | $-b$ | $z+1$ |
| omitted | $1$ | $1$ | $1$ |

The proof expands the two differences in the squared case. Exactly one
vanishes at either sign, and the other supplies a factor of two with the
sign appropriate to that difference. In the doubled case the correction
multiplies the character by its value at two, cancelling the division by
two. This accounts for the sign of the active doubled term. For nonzero
$b$ the argument is nonzero, since both the leading term and the
correction are nonzero. `rootConstant_mul_correction` multiplies the
identities over all orbits.

In an ultrametric root field where $\lVert p\rVert<1$ and $p$ is an odd
prime, suppose $z$ has finite order prime to $p$. On orbits whose
characters are trivial on norm-one units, assume both denominators have
norm one. The leading term and correction are then both one on these
orbits, by the prime-to-$p$ difference estimate and the unit norm of two.
`rootConstant_ramified` reduces the entire product to the remaining
orbits, with no condition on their denominators beyond nonvanishing.
