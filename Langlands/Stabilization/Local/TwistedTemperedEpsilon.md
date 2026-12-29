# Tempered spectra of the measured cuspidal defect

Mœglin–Waldspurger, vol. 2, VIII.4.4, pp. 977–978, deduces
cuspidality by proper descent and obtains the Schwartz property and
rationality in (6)–(7) from the two compact theta terms and a compact
correction. `TwistedTemperedEpsilonStatement` gives a criterion for
these conclusions on the span of **all** small tempered presentation
traces. It uses cuspidality to limit the transfer data required.

Keep the measured comparison, induction, expansion and descent
hypotheses of [TwistedHaarSchwartz](TwistedHaarSchwartz.md). The
ambient tests lie in the exceptional vanishing subspace there.
One linear map \(E\) into cuspidal almost compact classes and one
linear lift \(u\) to almost compact functions work before choosing
the spectral realizations. Both maps carry the respective Haar lines.
For each allowed distribution evaluation and Levi measure the pairing
of \(E\) with a measured geometric distribution is the endoscopic
integral minus the ordinary integral. In every Levi measure coordinate
the lift represents \(E\) and is bi-invariant under a compact open
subgroup, which may depend on the input.

For the spectral assertion use the following data.

* Choose full lattice coordinates \(e\) on the twisted height image.
  The conclusion supplies a real linear map \(p\) back to the
  space of functions on the fixed rational characters, inverse to
  \(e\) on this image. Identify the bottom space with the original
  Levi by an equality of source spaces. `transportTestClass` is the
  resulting identification on compact orbital classes. Require the
  bottom comparison to respect the slices in the chosen coordinates.
* Use a [tempered tower](TwistedTemperedTower.md) whose ordinary maps
  on strict pairs are the compact restrictions of solutions of the
  rational trace equations. Assume the named trace, comparison,
  support, polynomial integration and weighted character results,
  and the bottom [block expansions](TwistedTemperedTheta.md) along
  the specified rays \(r\).
* For the endoscopic class at the given input assume
  `EllipticDetection`. For each tempered presentation trace \(\chi\)
  there must be finitely many forms in the tempered span with
  [elliptic transfer expansions](TwistedTransferSpectrum.md) such
  that their simultaneous vanishing on a compact cuspidal class
  forces \(\chi\) to vanish there. `cuspCompact` means that the
  image in the almost compact quotient vanishes on the regular
  points from proper Levis.

This last assumption is a restriction to cuspidal tests of the
elliptic reduction in VIII.3.6, pp. 965–967. For example a finite
decomposition into such elliptic forms and terms annihilating
compact cuspidal classes gives the required implication. Neither a
uniform finite detecting family nor a transfer expansion for each
induced term is required. The existence of the input models and
the detecting families remains a representation-theoretic input.

In the original height space, the class and its representative
then have rapidly decreasing coefficients and rational spectra
with allowed rays \(p\circ r\) on the full tempered span. The
representative has the prescribed regular orbital values. For a
Levi measure \(dm=b\,dm_0\) those values use the input scaled by
\(b^{-1}\) in the fixed ambient measure coordinate.
