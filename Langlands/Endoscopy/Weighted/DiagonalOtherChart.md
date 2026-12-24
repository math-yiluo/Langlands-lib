# The two charts in one function field

Let \(s\ne r\) be the two sides of a diagonal pencil. Write \(B_i\)
for the descended coordinate rings and \(t_i\) for their parameters.
If \(E\) is a fraction field of \(B_r\), `otherChart` embeds \(B_s\) in
\(E\), with \(t_s\) mapping to the inverse of \(t_r\). The same field
\(E\) is a fraction field of \(B_s\) for this embedding.

The construction uses the localization and transition of
`DiagonalTransition`. The nonzero parameter of \(B_r\) becomes a unit
in \(E\), so the embedding extends over the overlap (`overlapMap`).
Injectivity on the chart gives injectivity on the localization.
Restricting from \(B_s\) to its overlap and using the transition gives
the claimed embedding, with the reciprocal relation inherited from the
transition. Both maps from the constant field agree.

For functions \(x\in B_s\) and \(y\in B_r\), `glues_iff_otherChart`
rewrites the gluing relation of degree \(m\) from `DiagonalSections` as
\[
  y=\operatorname{otherChart}(x)\,t_r^m
\]
in \(E\). Given any fraction of two elements of \(B_r\), both elements
glue to functions on the opposite chart for a common sufficiently large
degree. These new functions have images equal to the original elements
times the same nonzero power of \(t_s\). Cancelling that power gives the
desired presentation of the fraction (`otherChart_fraction`).
