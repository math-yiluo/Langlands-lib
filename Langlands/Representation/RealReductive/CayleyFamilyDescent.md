# Descent for an ordered family of real coroots

Let $F$ be a `CorootFamily` of length $m>0$. Its real roots are strongly
orthogonal, their number is the dimension of the split part of the Cartan,
and they account up to sign for all roots vanishing at the compact vector
$X$ of the family. `IsAdapted` imposes the following conditions on $F$,
a parabolic pair $P$ and a coefficient $\sigma$ of its zero Levi.

* The split part of $P$ is the split part of the Cartan of $F$.
* The simultaneous centralizer in $G$ of each proper initial segment of
  coroots is connected. In particular $G$ is connected.
* Each positive restricted root has positive first nonzero value along
  the ordered coroots, if it has a nonzero value.
* Each coroot sign has a nonzero eigenvector in $\sigma$ with its
  root-count parity eigenvalue.
* A discrete series on the identity component of the zero Levi embeds in
  $\sigma$ with trace-dual parameter vector $X$ in the ambient algebra.

For full real points and a unitary irreducible discrete-series coefficient,
`IsAdapted.hasLimitSumAt` gives an orthogonal Hilbert sum of $2^m$
irreducible unitary limits for normalized induction at zero exponent.
They share a compact Cartan and a parameter regular on compact roots with
trace-dual vector $X$. The count includes multiplicities.
`IsAdapted.hasFineInductionSum` and `IsAdapted.hasCayleyDecomposition` give
the fine induction sum and the transformed decomposition, respectively.

The proof derives the hypotheses of the rank-one iteration in
`CayleyVectorDescent` from the original family. Induct on $m-1$, varying
the ambient group. For $m=1$ apply `hasCayleyDescent_one`. Otherwise
`exists_corootChart_of_stronglyOrthogonal` isolates the first coroot in a
rank-one chart. Its split line is contained in the split part of $P$.
The first centralizer gives a connected zero Levi for this chart, so
`zeroLevi_isConnectedRealPoints_of_connectedSpace` and
`IsConnectedRealPoints.identityComponent` give full real points for the
next group. Choose an inner component constituent by
`exists_componentConstituent_hasSeriesVector`. The tail keeps the same
ambient vector by `tail_X` and inherits connectedness, chamber order and
parity by `tail_hasConnectedCentralizers`, `tail_inChamberOrder` and
`tail_hasParity`. Apply induction to this constituent. The head of the
family gives the chamber inequality and parity eigenvector for
`HasCayleyDescent.step`. The chart keeps all original compact directions,
so $X$ belongs to its zero Levi Cartan.

The covering condition on the roots implies an abelian compact centralizer
at $X$. Thus `HasCayleyDescent.hasSignedCayleyChain` yields a signed chain
with the prescribed vector. The doubling and fine induction conclusions
follow from `CayleySignedChain`.
