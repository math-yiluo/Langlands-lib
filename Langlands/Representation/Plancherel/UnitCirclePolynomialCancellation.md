# Cancellation of the unit-circle roots of a polynomial

`unitCircleRootFactor` multiplies the monic linear factors of a complex
polynomial whose roots have absolute value one. It uses the multiset of
roots, so each factor occurs with its multiplicity.

For a nonzero denominator \(b\), `unitCircleRootFactor_spec` shows that this
product divides \(b\) and that the remaining polynomial has no unit-circle
zeros. The same product divides a polynomial \(p\) whenever
\(\lVert p(z)\rVert \le c\,\lVert b(z)\rVert\) throughout the unit circle
for one real constant \(c\).

The proof removes one linear factor at a time by induction on the degree of
\(b\). At a unit-circle root of \(b\), the bound forces \(p\) to vanish.
After dividing both polynomials by that linear factor, multiplicativity of
the norm gives the same inequality away from the root. Continuity extends
it to the circle because the nonvanishing locus of a nonzero polynomial is
dense there. For this density, the proof uses finiteness of the root set
and infinitude of each nonempty open subset of the circle.
