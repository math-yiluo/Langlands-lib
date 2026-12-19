# Genericity by induction on the standard dimension

`ClassicalInductionStatement` gives the nonarchimedean induction in
Corollary D.1.3 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets*,
arXiv:2410.13504v3, pp. 180–181, conditional on the local comparison
data. The regular tests follow Appendix D.3, pp. 182–188.

Fix a family of `ClassicalPacket`s over a common catalog and spectrum.
Suppose character twists preserve the standard and Arthur dimensions.
Impose the following hypotheses at every tempered member of the family
and every Whittaker datum.

* For a singleton packet, either the group is trivial or there is a
  principal comparison `L` with `PrincipalInput` and ECR1.
  `PrincipalInput` supplies a tempered irreducible admissible general
  linear representation in the standard degree, its twisted extension,
  matching tests, the trace realizations and the regular expansion and
  transfer hypotheses of `SingletonApplicationStatement`. They include
  the norm formula conditional on unit action on the Whittaker space
  and the ordinary coefficient formula at the chosen regular orbit.
* For a larger packet, for every connected sign with nonzero class
  in the full component quotient there is an endoscopic split. Both
  factors belong to the family. The normalized regular comparison
  and ECR2 for finite sums of tensors hold for the split.

Then the given connected packet at every tempered member has exactly
one generic representation at each datum and its trace pairing is
identically one. The hypotheses use no genericity conclusion for a
packet in the family. The principal comparison occurs only in the
singleton branch. The other branch uses ECR2 on the indicated proper
splits. Recursive applications involve two strictly smaller individual
standard dimensions as in `Generic.Descent`.

The implication leaves the spectral and analytic inputs and the
realization of a family closed under these splits to applications.
