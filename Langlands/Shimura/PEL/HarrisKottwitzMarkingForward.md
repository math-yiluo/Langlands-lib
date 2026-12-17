# Forward shifts at a prescribed test position

For the datum $T$, `markingForward` moves a crystalline conjugator $y$ through
$s$ iterations of $z\mapsto\delta\sigma(z)$. The identity
`markingBack_forward` follows by iterating the one-step left inverse
`markingBack_of_step`.

`BinaryPosition.test_coset` records the double coset of the given point when
its binary elementary divisors have the Hodge counts. This extracts the exact
factorization used in `BinaryPosition.hodgeTranslate`. Minuscule exponents
and Frobenius invariance supply a cocharacter point in the support of the
test. Uniqueness identifies it with the diagonal representative. Factoring the
representative and removing the two level elements gives the asserted coset.

Suppose $y^{-1}\delta\sigma(y)=\delta'$ and the binary position with the
specified counts is given for $\sigma^s(\delta')$. In
`markingForward_position`, the identity `twist_iterate_markingBack` and the
left inverse show that the forward conjugator gives precisely
$\sigma^s(\delta')$ in the test double coset. This keeps the original $y$
for the unshifted integral lattice comparison.
