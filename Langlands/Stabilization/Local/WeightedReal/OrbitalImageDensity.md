# A global density from weighted images on compact pieces

Let \(X\) be a Hausdorff second countable smooth real manifold modeled on a finite dimensional normed space, with its Borel sets. Fix a sigma-finite measure \(\mu\) and a complex linear functional \(J\) on the smooth compactly supported complex tests.

`OrbitalImageDensityStatement` assumes that for each compact \(K\) there are finitely many measured spaces \((Y_i,\nu_i)\), measurable \(p_i:Y_i\to X\) and integrable complex weights \(w_i\) such that \((p_i)_*\nu_i\ll\mu\) and
\[
 J(f)=\sum_i\int w_i(y)f(p_i(y))\,d\nu_i(y)
\]
for every test with topological support in \(K\). All these data may depend on \(K\). Then there is one \(v:X\to\mathbb C\), integrable on every compact for \(\mu\), such that \(v f\) is integrable and \(J(f)=\int v f\,d\mu\) for every test.

This isolates the measure argument in Arthur, *The local behaviour of weighted orbital integrals*, pp. 255–256, Corollary 6.2. There the invariant reference measure is on the **induced union of orbits** described before (6.6). Comparison of the unweighted multiple integrals with that measure is a geometric input. In this formulation the comparison takes the form of absolute continuity of the image measures. The conclusion allows the integral descriptions on different compacts to be combined using a smooth partition of unity. It makes no identification of the induced union with the orbit of the original point.
