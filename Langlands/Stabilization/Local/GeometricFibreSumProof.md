# Proof of the stable fibre sum

`Langlands.Stabilization.Local.geometricFibreSum` proves
`GeometricFibreSumStatement`. This implements the two counting steps in
Mœglin–Waldspurger, vol. 2, X.3.2, printed pp. 1152–1153, with the
endoscopic inputs from vol. 1, I.4.17, pp. 111–112.

For the first equality `sum_free` uses the bijection
\((Z/O)\times O\to Z\) sending \((w,u)\) to \(u\) applied to the chosen
representative of \(w\). Projecting the image back to the orbit set
recovers \(w\). Equality of two images then forces the quotient of the two
group elements to fix the representative, so freeness gives injectivity.
An element and the representative of its orbit are related, giving
surjectivity. The pullback of a function on the orbit set is constant in
\(u\). Summing it multiplies its value by the group order. Apply this at
each datum with its actual `Out` action via `OuterCharts.free_iff`, then
combine the sums into the sum on `XE`.

For the second equality `refocus` uses symmetry and transitivity of
geometric conjugacy to view the same transversal at every one of its
members. This proves finiteness of the rational class set there and makes
its cardinality the same positive integer \(n\) throughout. At each pair
\(e\) and each representative \(y\), substitute I.4.17 (5) and replace
the sum of neutral quotient masses by \(c_y q_y\), using
`centralizerCount_eq`. By the common determinant condition and
`cancel_component`, the contribution including the outer group order
then equals
\[
 n\,\frac{q_y}{c_y}\,t^{-1}\left(\frac{c_y}{n}\right)^2 f(e).
\]
The field calculation cancels positive counts and the positive endoscopic
mass. Casting this identity into the complex numbers and summing in \(y\)
allows cancellation of \(n\). Interchanging the two finite sums gives the
claimed formula, including the case of an empty endoscopic fibre.
