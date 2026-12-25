# Proof of height support in the semisimple equisingular case

`twistedHeightLaws` proves the height and cutoff assertions of
`TwistedHeightLaws`, using the rational chart in Mœglin–Waldspurger,
vol. 1, II.1.6, printed p. 197, before the recursion for the invariant
integral of II.1.7(1), printed p. 198.

The zero origin identifies the coordinates with those of `localHeight`,
so `exp_localHeight` gives the absolute-value normalization. Surjectivity
is range restriction, and subtraction of heights gives the kernel
criterion for a pair of points. At $g^{-1}x\theta(g)$, each coordinate is
$$-H(g)(\chi)+H(x)(\chi)+H(g)(\theta^*\chi).$$
This uses `localHeight_restrict`. The first and last summands cancel by
the defining condition on `FixedCharacter`.

When $\omega$ kills the connected centralizer's rational points, evaluate
the quotient integrand on a representative. Twisted conjugacy invariance
moves the height multiplier outside the character-weighted value of the
test. In the other case both integrands vanish by definition. The volume
factor is unchanged. Extracting the scalar from the integral and commuting
it past the discriminant proves the multiplier identity without modifying
any measure.

The point multiplier at the orbit height acts by one. Its product with
any compact test agreeing on that fibre with an almost compact test is
exactly the defining slice of the latter. This yields both the extension
identity and independence of the chosen compact representative there.
