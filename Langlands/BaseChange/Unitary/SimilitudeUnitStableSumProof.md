# The unit contribution to a stable sum

`Langlands.BaseChange.Unitary.similitudeUnitStableSum` proves `SimilitudeUnitStableSum`.

For an adelic point $y$, let $y_S$ retain its coordinates in a finite set $S$ and be the identity elsewhere. By `tendsto_truncate` the finite part of $y_S^{-1}y$ tends to the identity. Eventually it belongs to the open product level. Fixing one such $S$ proves the assertion about the components of $y$ outside $S$.

Apply this to a rational point and omit the finitely many places where the test need not be the level indicator. The lemma `positive_fibre` writes each orbital integral as the complex image of a nonnegative real integral, using `integral_complex_ofReal` for the total Bochner integral. This requires no integrability assumption on the other classes.

The representative covering the rational point has the same orbit as that point. This orbit is closed by `similitudeRationalOrbitClosed` for the identity automorphism. The descended test is continuous and integrable by the closed orbit theorem, and takes the value one at the coset of a conjugator. The compatible quotient measure is positive on nonempty open sets. Thus the real integral on this class is strictly positive, as is the sum.
