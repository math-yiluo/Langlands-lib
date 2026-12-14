# Scalar character coefficients of a translated trace

`ScalarTraceFamily` models scalar translation of a family of operators $R(h)$ on a complex Hilbert space. For a continuous surjection $p:X\to Y$ of commutative groups onto a compact group and a strongly continuous isometric action $\pi$, each matrix coefficient of $\pi(x)R(h)$ integrates $h(s)q(p(x)p(s))$ against Haar measure on $X$. The continuous weight $q$ depends only on the two vectors.

For trace-class $R(h)$, `exists_trace` descends the trace of these translates to a continuous function $t$ on $Y$. Equality on fibres follows from the matrix coefficients, continuity from `continuous_translatedTrace`, and descent from the open mapping theorem.

Suppose $g$ integrates every continuous function pulled back from $Y$ as integration against $\overline\chi$ times Haar measure $\nu$ there. When $R(g)$ too is trace class, `coefficient` proves

$$
\int_Y \overline{\chi(z)}t(z)\,d\nu(z)
=\left(\int_X h(s)\chi(p(s))\,d\mu(s)\right)\operatorname{tr}R(g).
$$

This is a derived Fourier identity for recombining scalar projections. Fubini on the compactly supported integrands and translation invariance give the corresponding operator identity on matrix coefficients. `integral_translatedTrace` then passes to traces.
