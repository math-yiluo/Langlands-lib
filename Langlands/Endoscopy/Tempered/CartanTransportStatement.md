# Cartan measure transport for ordinary comparisons

`Langlands.Endoscopy.Tempered.CartanTransportStatement` concerns two regular
Lie algebra elements in affine groups locally of finite type over a
nonarchimedean local field of characteristic zero. Choose regular charts
representing their stabilizers, an isomorphism of the two tori and a linear
equivalence \(e\) of the Cartan subalgebras induced by this isomorphism.
Give each rational stabilizer Haar measure of volume one on its largest
compact open subgroup.

* If \(dV\) satisfies `CartanExponential` for the first Haar measure,
  \(e_*dV\) satisfies it for the second. The condition compares the measure
  of each sufficiently small open neighborhood of zero with the measure
  of its exponential image.
* For kernels with these stabilizer measures and the same additive
  character, `CompatibleAt` for this equivalence is equivalent to equality
  of the two restricted pairings under \(e\).

This is a derived normalization lemma for comparing Fourier orbital kernels
in the local character expansion used in AGIKMS, Appendix D.4, pp. 188–189.
It allows the additive Cartan measure to have the scale determined by the
exponential chart. It makes no self-duality assumption on that measure.
