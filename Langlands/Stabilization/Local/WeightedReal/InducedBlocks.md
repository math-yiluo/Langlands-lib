# A block norm criterion for common induction

`InducedBlocksStatement` gives a way to check two of the uniform estimates
needed for `WeightedDecayStatement` in the setting of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, volume 1, V.1.2, pp. 470–471.
It is a derived result about the compact picture.

Fix a parabolic pair and an admissible unitary representation of its zero
Levi with finite-length Harish-Chandra module. Every bound of the form
\(C\dim\tau\) on inducing compact multiplicities gives the corresponding
bound for common induction at every complex exponent. This permits a
prescribed dependence of \(C\) on the inducing representation.

Take an adapted basis and let \(z\) be one minus the compact Casimir. At
exponent zero the induced representation is admissible. In the canonical
compact decomposition of its finite vectors, \(z\) acts on each block by
a real scalar \(c_i\ge 1\). Here the action is taken on smooth vectors via
the exponential chart. Let \(\ell_i\) be any continuous extensions of the
compact projections. For block endomorphisms \(M_i\), suppose the graph
of \(W\) consists of exactly the pairs \((x,y)\) satisfying
\(\ell_i y=M_i\ell_i x\) for every \(i\).

For every exponent \(\nu\), natural number \(n\) and \(b\ge 0\), the
finite-vector estimate for \(W\) by \(b\) times the norm of the action
of \(z^n\) at \(\nu\) is equivalent to
\[
  \|M_i\|\le b c_i^n\quad\text{for all }i.
\]
The criterion applies to the projections and maximal graphs produced by
`InducedAnalyticStatement`. Its derivation uses uniqueness of continuous
extension from the dense compact-finite vectors, uniqueness of an operator
from its graph, the criterion at zero in `BlockSobolevStatement`, and
transport in `InducedSobolevStatement`.
