# Inverse pairs when no finite places are selected

Set $S=\varnothing$ in `Row d W` over a number field $K$. A window $W$ may exclude all rows. Whenever a regular rational norm-one point $v$ belongs to `Row d W`, so does its inverse, since the finite coordinate space is a singleton. `inverseRow` gives this involution. It has no fixed point because inversion changes the sign of the nonzero imaginary coordinate.

For $d$ nonsquare over $K$ and a nonempty tuple of distinct real places, `traceRow_eq_iff_inverse` identifies the whole fibre at $v$ with $\{v,v^{-1}\}$. Equality of the half traces at just one real place gives equality of their values over $K$ by injectivity of the embedding. Apply `torusTrace_eq_iff` there. Conversely inversion preserves the real coordinate and the finite local tuples are equal.

`traceRow_mass` sums the two masses in this fibre, extending the sum over the support by zero when either point is absent. `traceRow_mapDomain_iff` checks equality of pushforwards on these fibres and uses vanishing off the range.

Now take finitely many selected real places where $d$ remains nonsquare, $W$ open and a finite family of distinct central tuples with zero imaginary coordinates. By `agreeOnImage_iff` and the fibre computation, `agreeOnImage_iff_inverse` characterizes equality of finite torus expansions on the transfer image. Their central masses must agree after collection, and the regular coefficient vectors must satisfy
\[
  b(v)+b(v^{-1})=b'(v)+b'(v^{-1})
\]
for every regular row. `inverseRow_indistinguishable` gives an example for each such row. Keep any common singular part and place unit mass at $v$ in one expansion and at $v^{-1}$ in the other. The trace pushforwards coincide, but `torusExpansion_eq_iff` separates the two expansions on the full space of tests.
