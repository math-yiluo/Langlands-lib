# Matrix coefficients in the ordinary level trace

For testing character identities as in Arthur, *A stable trace formula I*,
§3, pp. 38–39 and §6, pp. 88–89, (6.6), this module computes the ordinary
side on a two-sided convolution. Fix a level kernel \(k\), a unitary class
\(\pi\) with the specified central character, and put \(T=\pi(k)\).
`LevelKernel.density` is the function
\[
 d(g)=\operatorname{tr}(T\pi(g)T^*).
\]
The operator \(T\) has finite-dimensional range by the level kernel
hypothesis. For an orthonormal basis \(e_i\) of that range, put
\(v_i=T^* e_i\), viewing each \(e_i\) in the representation space.
Factoring through the inclusion of the range and reversing the two maps
in the trace gives
\[
 \operatorname{tr}(T S T^*)=\sum_i\langle v_i,S v_i\rangle
\]
for every bounded operator \(S\). This includes the empty sum for zero
range. In particular `density_coefficients` expresses \(d\) as a finite
sum of continuous matrix coefficients.

For a compactly supported continuous middle factor \(b\), the action of
the centrally projected test is \(T\pi(b)T^*\). Applying the same formula
and integrating each coefficient gives `trace_density`,
\[
 \operatorname{tr}\pi(\mathrm{test}_k(b))=\int b(g)d(g)\,dg .
\]
The level trace requires traceability of the class. Compact support of
\(b\) and continuity give integrability of each scalar and vector
integrand. If a measurable parameterization \(p:X\times Y\to G_V^Z\)
pushes a product of s-finite measures forward to the level measure,
`trace_fibres` rewrites this integral as the iterated integral in \(y\)
then \(x\). Here \(G_V^Z\) denotes the level height domain. No injectivity
of \(p\) or factorization of the representation is required.
