# Transfer of the regular part of a germ expansion

`Langlands.Endoscopy.Tempered.OrbitalTransferStatement` gives sufficient
orbital hypotheses for `Transfers` in the coefficient calculation of
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, Appendix D.3–D.4, pp. 183–189. The reduction to coset equations
and to one common ray is a derived criterion.

Let \(A_q,B_q\) be two families of weighted sums of orbital integrals
indexed by the same set. A pair of Lie algebra tests \(\phi,f\) matches
if \(A_q(\phi)=B_q(f)\) for every \(q\). Fix the additive character,
nondegenerate symmetric forms and additive Haar measures on both sides.
Write \(\gamma\) for the quotient of the two Weil indices in
`fourierTransferFactor`, with the source in the numerator.

* `CosetVolumes` and `CosetIntegrals` impose finite systems of equations
  for orbital volumes and character integrals with this \(\gamma\).
* The differences between the ambient dimensions and the regular orbit
  dimensions \(d,d'\) are equal, and `OrbitalNeighborhoods` relates the
  group matching relation to the two charts near the identity.
* On each side `CharacterGerm.InvariantFiber` requires a continuous
  invariant map with a finite orbit decomposition of the fiber through
  zero, invariant distributions with the specified supports there, and
  square homogeneity of the regular and smaller orbit distributions.
* Choose \(s\) with \(s^{2n}\to0\) and \(|\operatorname{dilationRadius}(s)|<1\).
  For a fixed \(q_0\), `CommonRay` requires the two normalized dilates
  of \(A_{q_0},B_{q_0}\) to be \(c_n A_{q_n},c_n B_{q_n}\) for all
  sufficiently large \(n\). `RegularSlices` gives the local quotient
  volume calculations at \(q_0\) with weights \(\Delta\) and \(1\).

Every source test then admits a match. Matched pairs remain matched
under \((\gamma\widehat\phi,\widehat f)\), and satisfy
\[
  \sum_{p} D'_p(f)=\sum_o\Delta(o)D_o(\phi)
\]
for the regular orbital distributions. For any common sequence of units
and charts realizing the normalized dilations with supports shrinking
to the identity, the resulting group tests eventually match as well.
The sequence in the charts can differ from the one used for `CommonRay`.
The criterion leaves the finite systems, the geometric hypotheses and
the normalization of \(\Delta\) at a distinguished orbit to applications.
