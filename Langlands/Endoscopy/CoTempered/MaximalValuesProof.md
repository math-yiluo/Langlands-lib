# Proof of the compact evaluation criterion

`MainDiagram.maximalValues` proves `MaximalValuesStatement`. A normalized
family takes finite limits at zero by `Continued.value`. Apply this to the
flat family given by the chart and evaluate on $K$ to get `CompactValue`.

Conversely take a flat section $f_s$, a test $\omega$ and $g=pk$ with
$p\in P$, $k\in K$. Write $m=w^{-1}\operatorname{pr}(p)w$. The covariance
law of the image and `IsLine` give
$$
 \omega((R_s f_s)(g)) = e^{s a(m)}
 (\omega\circ (\delta_P^{1/2}(p)\pi_0(m)))((R_s C_{0,s} f_0)(k)).
$$
Here `Series.eq_chart` identifies $f_s$ with $C_{0,s} f_0$. This is the
calculation in `reduce_coeff`.

`Series.clearedCoefficients` gives meromorphy at every parameter and
analyticity on a common punctured neighborhood of zero. By the identity
theorem the nontrivial entire denominator is nonzero in a punctured
neighborhood of each point. There the compact coefficient is a quotient
of analytic functions, and multiplying by the exponential preserves
meromorphy. At each point where the denominator is nonzero, the quotient
is analytic on a neighborhood. The denominator in `Series.ClearedValues`
is independent of the section, compact argument and linear form, so its
nonvanishing near zero works for every flat coefficient at once.

If the left side has a finite punctured limit at
zero, division by the exponential gives the same limit for the compact
coefficient. Its value at zero is that limit by `CompactValue`, and the
exponential is one there. This proves both clauses of continuation. For
the integral identity, inverting the reciprocal of the given multiplier
recovers the multiplier itself.
