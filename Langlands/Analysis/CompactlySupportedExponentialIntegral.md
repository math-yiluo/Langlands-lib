# Entire exponential integrals on compact support

Let \(X\) be a topological space with its Borel measurable structure, let \(\mu\) be finite on compact subsets, and let \(V\) be a complex normed space. For continuous functions \(q_i\colon X\to\mathbb C\), indexed by \(\operatorname{Fin}(d)\), and a continuous compactly supported amplitude \(a\colon X\to V\), `differentiable_exponentialIntegral` proves complex differentiability everywhere of
\[
z\longmapsto \int_X \exp\!\left(\sum_i z_i q_i(x)\right)a(x)\,d\mu(x).
\]
The integral uses Mathlib's Bochner integral.

The proof restricts the integral to the compact support \(S\) of \(a\) and uses the pullback of \(\mu\) to \(S\), which is a finite measure. The exponent is a continuous linear function of \(z\) with values in the Banach algebra \(C(S,\mathbb C)\). Its algebra exponential is analytic and agrees pointwise with the scalar complex exponential by the exponential's compatibility with the evaluation algebra homomorphisms. Integration against \(a|_S\) is a continuous linear map on this algebra, bounded by \(\|a|_S\|_\infty\mu(S)\). Composing these maps proves the assertion.
