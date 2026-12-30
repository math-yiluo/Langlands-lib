# Twisted integral comparisons for full orthogonal lifts

Fix a bicontinuous rotation model $M$ and a complex chart. For each oriented class $X$ choose an extension $W_X$ of the chosen representative to the full real orthogonal group on its original Hilbert space. Let $W_X[\rho_X]$ denote the extension given by [orthogonal labelling](ProductRealRotationOrthogonalLabels.md) with reference $W_X$ and row label $\rho_X$. Use the chart to view it on the semidirect product. Write $T$ for its integrated component trace. Then `orthogonalTraceTransform` is the sum

$$
\sum_X \rho_X(Y.\mathrm{equiv}(r,a))\, T_{W_X[\rho_X]}(a^{-1},f).
$$

The definition uses `finsum`. In the comparison below there are finitely many oriented classes. By `orthogonalLabels_toLift` and `traceTransform_extended` this sum equals the [trace transform](ProductRealRotationTraceTransform.md) of the reference family transported to the semidirect product. This is `orthogonalTraceTransform_eq`.

## Criterion at the negative component

`existsUnique_orthogonalTraceTransform_iff` assumes positive $m$, connected real points, a compact Cartan with preconnected Cartan subgroup, a positive system and linearly independent frame forms. Use Haar measure on the norm-one slice, orthogonal blocks, a matching discrete parameter with stable section, an oriented spectrum and `Chamber.StableSource`.

Take a measure space $(S,\nu)$, a weight $w_f(y)$ for each smooth test $f$ and proposed component values $V_r(y)$. For each $f$, almost everywhere where $w_f(y)\ne 0$, assume a chart realizing the full orthogonal element at the specified plane signs $t(y)$ and compact torus point $p(y)$, distinct eigenvalues in the indicated array, and `Chamber.FactoredComparison` for $V(y)$. The following are equivalent.

* There is a unique family $W$ such that for every $f,r$ the density $w_f V_r$ is integrable and its integral is the displayed sum at $a=-1$.
* For every $X,f$ the function
  $$
  b_{X,f}(y)=w_f(y)\,\mathrm{twistedValue}(t(y), C.\mathrm{shiftedWeight},p(y),X)
  $$
  is integrable. Its integrals satisfy the [common test criterion](ProductRealRotationTraceSlice.md). Thus one test $k$ gives integral one for all $X$, and for every $X$ and nonzero vector of its representative the ordinary trace average at $(k,f)$ gives $\int b_{X,f}\,d\nu$ for every $f$.

The discrete and spectral hypotheses give an ordered presentation, a bijection of support signs and existence of reference lifts. Transport unique existence through the product of the chart equivalences `liftEquiv`. For each test, [the factored density comparison](ProductRealRotationTraceDensity.md) transports both integrability and the equalities to individual traces. Apply `existsUnique_traceIntegrals_iff`. This reduction neither constructs the geometric data nor identifies the normalization with a Whittaker normalization.
