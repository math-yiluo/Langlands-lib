# Spherical integrability from shell estimates

Knapp, *Representation Theory of Semisimple Groups* (1986), §VII.8,
deduces the \(L^{2+\varepsilon}\) integrability in (7.48) from the
spherical bound in Proposition 7.15(c) and the Cartan density bound in
(7.47).

`SphericalXiShellBoundsStatement` quantifies over each inner-type
linear real reductive group, every Borel Haar measure on its zero group
and every choice of Iwasawa coordinates on the ambient group. There is
one countable measurable cover \(S_n\) of the zero group satisfying
both estimates. For each \(a>2\) the Haar mass of \(S_n\) is bounded
by a constant times \(e^{an}\). For each \(0<b<1\) the ambient
spherical function restricted to \(S_n\) is bounded by a constant times
\(e^{-bn}\). These rates allow the polynomial factors from Cartan
integration and the spherical estimate.

`sphericalXiLp_of_shellBounds` proves the implication from these
estimates to `SphericalXiLpStatement`. For \(p>2\), the proof chooses
\(a>2\) and \(0<b<1\) with \(a<bp\). The integral of \(\Xi^p\) on
each shell is bounded by a constant times \(e^{(a-bp)n}\), and the
sum over the cover is finite by geometric convergence.
