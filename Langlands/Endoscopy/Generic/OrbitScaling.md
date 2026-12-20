# Square homogeneity of an orbital measure

AGIKMS use homogeneity of nilpotent orbital integrals in Appendix D.3,
p. 184. `OrbitScalingStatement` gives a sufficient condition derived
from the change of Haar measure on the stabilizer. It applies to any
orbit for which the following calculation is available.

Let a second countable locally compact Hausdorff group \(G\) act
continuously on a finite dimensional space \(Y\) over a nonarchimedean
local field \(F\), commuting with scalars. Write \(S=G_x\) for the
stabilizer of \(x\). Suppose \(D\) is given by a compatible quotient
orbital measure as in `QuotientOrbital`. For every \(t\in F^\times\)
require \(u\in G\) with \(ux=t^2 x\) such that conjugation \(\alpha\)
by \(u\) preserves \(S\) and
\[
  \delta_S(\alpha|_S)/\delta_G(\alpha)=|t|_F^d .
\]
Here \(\delta\) denotes `mulEquivHaarChar`, the factor by which an
automorphism scales Haar volumes. `OrbitModulus` quantifies over the
locally compact and Borel structures on the stabilizer compatible with
its given topology.

Then for every Schwartz–Bruhat test \(f\),
\[
  D(y\mapsto f(t^{-2} y))=|t|_F^d D(f).
\]
One must still calculate the modulus and identify the exponent for
the particular orbit in an application.
