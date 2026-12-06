# Cohomology as compact intertwiners for a Harris summand

Let \(S\) be a compact- and Lie-stable subspace of the compact-finite part
of a Harris real representation, and let \(W_{\mathbb C}\) be the complex
scalar extension of the finite-dimensional algebraic coefficient. Assume
unitarity on the absolute multiplier-one group, the dual infinitesimal
character, and inverse central characters for the representation and
coefficient as in `harrisPacketSummandUnitaryCohomologyEquiv`. In each degree
\(q\), `harrisPacketSummandCohomologyEquivIntertwiners` identifies the relative
cohomology with
\[
\operatorname{Hom}_{K^1}\!\left(
  \bigwedge\nolimits^q(\mathfrak g^1/\mathfrak k^1)
  \otimes W_{\mathbb C}^{\vee},\,S
\right).
\]
Here \(K^1\), \(\mathfrak g^1\), and \(\mathfrak k^1\) come from the matrix
unitary stabilizer pair, and the two module actions restrict along the
unitary pair inclusion.

The proof uses the equal-Casimir argument for differential vanishing as in
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, II.3.1. On the distinguished traceless
factor the trace Casimir has the same scalar action on \(S\) and on
\(W_{\mathbb C}\). Unitarity gives skew-adjointness for the relevant real
directions on \(S\), and the compact coefficient form gives the skew-adjoint
action on \(W_{\mathbb C}\). The equal-Casimir theorem for the distinguished
factor then forces the Chevalley–Eilenberg differential to vanish there.

Every direction of \(\mathfrak g^1\) is represented modulo \(\mathfrak k^1\)
by a direction in the distinguished factor. Pullback of a relative cochain
along the factor inclusion commutes with the differential, and the
differential itself vanishes on compact arguments. Evaluating it on tuples
from the distinguished factor therefore proves its vanishing on the unitary
pair. The cocycles are all relative cochains and the coboundaries are zero.
The cohomology restriction and the cochain equivalence with compact
intertwiners give the displayed isomorphism.
