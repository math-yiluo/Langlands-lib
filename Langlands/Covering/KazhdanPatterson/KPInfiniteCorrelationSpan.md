# Spanning smooth kernels on the infinite adelic group

For a number field $K$ and $r\geq 0$, let $G=\mathrm{GL}_{r+1}(\mathbb A_{K,\infty})$ with its `leftHaarMeasure` $m$. The linear map `kpKernelFromModel` pulls smooth compact tests on the group of units of the archimedean matrix algebra back to $G$ by `archimedeanGLCoordinates`.

`kpInfiniteCorrelationSpan` proves that every smooth compact kernel on $G$ belongs to the complex linear span of the correlations
$$
 g\longmapsto\int_G \overline{s(x)}\,s(xg)\,dm(x)
$$
for smooth compact $s$. In particular, this is a finite linear combination.

Transport $m$ to the matrix model. Its image is Haar and invariant under inversion by `kpTraceLinearHaar_inv` and invariance under transport. Apply `kpArchCorrelationSpan` for the identity homomorphism of that model to the given kernel in coordinates. Pull the resulting span back by induction on membership. For each generator the change of variables for the pushed measure and multiplicativity of the coordinates give exactly the correlation of the pulled-back test. Linearity handles zero, sums and scalar multiples. This specializes the manifold result to the kernels used in the trace comparison.
