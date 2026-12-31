# Extension by zero and the full-Levi invariant integral

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), V.1.12, pp. 490–491, finish the proof of (1) by using a test
supported on one component. The invariant identity used in that last step,
specialized to the full Levi, is
\[
 I^{K\tilde G}_{K\tilde G}(d,f_{K\tilde G})
    = I^{\tilde G_i}_{\tilde G_i}(d_i,f).
\]
Here \(d\) can be any distribution in the measured span of the geometric
semisimple fibres. The argument does not require it to be transferred.
The full-Levi integral is evaluation, as in V.1.3, pp. 474–475, and
V.1.10, p. 489. There are no proper intermediate Levi terms.

`kComponentGeom` is the sum of the component spaces over the intersections
of those classes with component \(i\). `kComponentRestrict` is precomposition
with `KOrbital.inject`. It lands in this sum by the support description
`KOrbital.mem_over` on each fibre. The component coordinate maps use the
Haar measure of the component orbital integrals. `kComponentInvariant` uses
`HaarLine.pairing` on the component quotient and this sum of distributions.

Write \(a_i\) for `KOrbital.atComponent`, from the common measure line to
the component line, and \(j_i\) for extension by zero on orbital quotients.
On pure tensors the two maps of `KRealComponentStatement` are
\[
  \texttt{kExtendTest}(f\otimes n)=j_i f\otimes a_i^{-1} n,\qquad
  \texttt{kProjectDist}(d\otimes m)=(d\circ j_i)\otimes(m\circ a_i^{-1}).
\]
Thus each side of the identity contracts the Haar factors to
\(m(a_i^{-1}n)\), with no index or volume factor.

The statement asserts bijectivity of the simultaneous distribution
projection, compatibility with `KOrbital.split` on every measured fibre,
the value of the extended test in every component, and the displayed
identity for arbitrary tensors. In the compatibility formula, for each
semisimple \(s\), the variable \(d\) ranges over
\[
 \mathrm{geomOver}(C,\{t\mid K.\mathrm{Semisimple}(t)
         \land K.\mathrm{Conjugate}(s,t)\})\otimes_{\mathbb C}\mathrm{DualMes}(C).
\]
This uses all geometric conjugates even at singular semisimple points.
In particular there is no extra Galois condition (st1) on \(t\).
The bijection is the finite-component
direct sum description extended from individual fibres to their span.
This gives the invariant step of V.1.12 for the full Levi. The transfer
comparison and the case of a proper Levi are outside the assertion.
