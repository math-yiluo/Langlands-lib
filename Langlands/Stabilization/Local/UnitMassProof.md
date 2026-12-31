# Proof of positivity of the stable unit integral

`unitMass` proves [UnitMass.Statement](UnitMass.md), the local positivity
step in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.7.7, printed p. 1240, after (1). The hypothesis in
X.3.5, p. 1165, puts the chosen point in the hyperspecial coset at each
place outside the level. Here we work at one finite place and allow
any compact open set \(K\). The [outside product](OutsideUnits.md) also
requires a normalization at almost all places.

## The rational orbit

For a strongly regular rational representative \(p\), write \(H\) for
the rational points of the neutral centralizer and \(\nu_p\) for the
given measure on \(H\backslash G(F)\). The map
\(\pi(Hg)=g^{-1}p\alpha(g)\) is continuous by joint continuity of
twisted conjugation and the quotient topology (`continuousOrbit`).
Thus \(U=\pi^{-1}(K)\) is open. On each coset the triviality of the
character (`R.trivial`) reduces `weightedOrbit` to \(1_U\).

The convergence field `A.d` gives integrability of this indicator.
Since its constant value on \(U\) is nonzero, `integrableOn_const_iff`
gives \(\nu_p(U)<\infty\). Also, `IsCompatible.isOpenPosMeasure` in
[QuotientMass](../../Analysis/Local/QuotientMass.md) gives
\(\nu_p(U)>0\) whenever \(U\) is nonempty. Finiteness ensures that
this strict inequality survives conversion to a real volume.

Integrating the indicator gives the real volume embedded in the complex
numbers. The normalizing square root is real and nonnegative by
definition and strictly positive by `Source.discriminant_ne_zero`.
Hence `rational` identifies the normalized integral with the real mass
\[
  |D(p)|^{1/2}\,\nu_p(U) \ge 0.
\]
If \(U\) is empty the volume vanishes. Otherwise a representative of a
coset in \(U\) gives a rational conjugate of \(p\) in \(K\), and every
such conjugate exhibits a coset in \(U\). This proves the rational
criterion for strict positivity.

## The stable class

Apply the stable row identity of the assumed
[SourceStabilityLaws](Weighted/SourceStabilityStatement.md) to the
class of the test. Summing the rational formula over `(R.classes p).reps`
gives the image of `stableMass` in \(\mathbb C\), with coefficient
one for each rational orbit. The real sum is nonnegative. A positive
sum has a positive summand, whose rational conjugate in \(K\) is
geometrically conjugate to \(p\) by compatibility with scalar extension
and transitivity. Conversely the covering property supplies such a
summand for every point of \(K\) geometrically conjugate to \(p\).
All other summands are nonnegative. The identity conjugation gives
the last assertion when \(p\) itself lies in \(K\).
