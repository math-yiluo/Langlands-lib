# A double coset formula with positive subgroup mass one

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
§16.1, Definition 16.1 and Proposition 16.3, pp. 149–150, decomposes
the local unit integral into rational classes. Remark 17.7, p. 173,
uses compatible centralizer measures for the paired comparison
(`halleck-dube-2611-26750-v1`, SHA-256
`c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`).
Here we derive a counting formula which keeps track of a change of
centralizer measure.

Let \(T\) be the torus identified with each stabilizer by the charts
\(f_c\). Let \(V\) be the common norm kernel of its rational characters,
the maximal compact subgroup. Write \(P\) for the positive subgroup
`torusPositive` and \(r=[V:P]\) for `compactOrder`. This is a positive
integer by compactness of \(V\) and openness of \(P\). For a compact
open subgroup \(K\) of ambient mass one, let \(W_c\) be the
[weighted double coset count](WeightedCount.md) for class \(c\),
computed using \(f_c(V)\) for the maximal compact stabilizer. The
definition `torusClassCount` is

\[
  \frac{1}{r}\sum_c |D(X_c)|^{1/2}\, W_c .
\]

As in `weightedCount`, the count is a sum in the extended nonnegative
reals and is converted to a real number by `toReal`. The formula uses
Lean's integral convention and asserts no finiteness of the support.

Suppose the stabilizer measures are transported from a common measure
\(dt\) on \(T\), and \(dt(P)=a\) with \(0<a<\infty\). Assume the
weighted unit is right \(K\)-invariant. Then
`InducedByTorus.torusClassCount_eq` identifies this count with \(a\)
times the ordinary integral with trivial character. Indeed each chart
transports the maximal compact subgroup to a maximal compact subgroup
of mass \(ra\), by the finite index formula. `Measures.divide` divides
all stabilizer measures by \(ra\) and multiplies all quotient measures
by \(ra\). The two changes cancel in the quotient integral formula.
Now `unitTerm_eq_count` applies in every class, and `value_scale`
extracts the common factor. Division by \(r\) leaves \(a\).

For a `LocalLieFamily`, `torusClassCount_local` verifies the hypotheses
on \(K\) using the integral points of the ambient model, their normalized
Haar mass and right invariance of the weighted unit.
