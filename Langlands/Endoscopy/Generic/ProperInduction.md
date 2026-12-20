# Generic induction over proper endoscopic factorizations

`ProperInductionStatement` is the finite-place implication of Theorem
D.1.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
p. 180, with the geometric and analytic background of §D.3,
pp. 182–188, made explicit. In this formulation those background
facts are hypotheses. One must supply them for the local groups in
question to apply the result.

Fix a Whittaker datum $w$, a tempered parameter $\phi$ over the local
Weil group with its Deligne factor and a smooth packet $Q$. The
pairing uses the characters of pairwise inequivalent irreducible
representations of the finite component group. It allows characters
of degree greater than one. The dual group in the given matrix
realization is algebraic.

`ProperPackets` describes the constructed endoscopic packets and their
matching relations. For each proper factorization, some realization
must have the same image of its L-embedding in the ambient L-group.
This accommodates different matrix models. The embedding in every
realization factors the full parameter through the lower tempered
parameter. Its image on the dual group is the connected centralizer of
the chosen element. Properness means that this connected centralizer
is strictly smaller than the dual group. The stable weights are traces
at the identity and stay fixed under change of Whittaker datum.

For every such proper realization `EndoscopicPacket.Germs` supplies the
local character germs and Whittaker data on the same ground field.
The explicit inputs of `GermComparison` include lattice approximations,
multiplicity at most one for each individual representation, orbital
and Fourier transfer and the local normalization comparisons. The
Haar measures are regular and right invariant. The source group is
sigma-compact. No regular coefficient identity or existence of a
generic member of the original packet is assumed.

Under this background the three hypotheses are as follows.

* The original packet has more than one member.
* For every proper realization the stable distribution agrees, on
  matching tests, with the distribution weighted by the traces of
  the original packet at that component element (`ECR2`).
* For every proper realization D.1.1 holds on the lower packet for
  each Whittaker datum (`LowerStrong`).

The conclusion `SmoothConjecture w Q` gives a unique member admitting
a nonzero Whittaker functional and the constant trace one for that
member. In particular the use of the original packet's ECR2 is
explicit. As in Remark D.0.1, p. 180, this argument can supply a
lower-rank conclusion in D.2.1 once the requisite identities are
available there. It gives no justification for assuming a same-rank
ECR2 in that argument.
