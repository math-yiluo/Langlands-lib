# Connected comparison using the two Whittaker models separately

`TensorComparisonStatement` gives a way to form the connected comparison
at a split of a classical parameter in the packet argument of AGIKMS,
arXiv:2410.13504v3, Appendix D.3, pp. 183–184. The two endoscopic groups
can have separate Whittaker lattice constructions.

Fix a classical packet with a Whittaker datum, a factorization, and
coordinates on the source and each factor. Take right invariant Haar
measures as in the statement, a common additive character, and character
germ models $A,B,B'$ for these three packets. Let $T$ be a tensor
expansion of $B,B'$. The hypotheses are the following.

* The source satisfies `Orbital` and `AtOrbit` for the given datum at
  a designated regular index. Each factor satisfies `AtOrbit` at every
  regular index for the respective chosen datum. This includes the
  support exclusions, Whittaker lattices and individual multiplicity
  bounds.
* Both factor actions are continuous and commute with scalar multiplication.
  The given invariant maps for the factors satisfy `InvariantFiber`.
  Each of the three germ models has `Symmetry` for its coordinate
  automorphism.
* The Weil data for the source and product forms satisfy `Kottwitz`.
  The specified source transfer weight at the designated index equals
  the normalized nilpotent factor at one.
* A sequence of nonzero scales tends to zero. For the given Lie matching
  relation, `GermModel.TransfersTo` holds from $A$ to the model of $T$
  for `averagedMatching`. This means that on every pair of scaled charts,
  `Transfers` holds with the Fourier transfer factor of these forms and
  the specified weight function. It includes existence of Lie matches,
  eventual group matching, stability under the normalized Fourier
  transforms and the regular distribution identity.

Then `ClassicalPacket.Comparison` is inhabited. In particular the regular
test includes the indicator formula for product Whittaker functionals,
and its matches admit realizations on connected tests with finite sums
of endoscopic tests. The hypotheses on transfer and the Weil data remain
inputs to this result.
