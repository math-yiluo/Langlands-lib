# Imaginary induction through a connected intermediate zero Levi

Let $S$ be an inducing pair in a group satisfying
`IsConnectedRealPoints`, with an irreducible discrete series $\sigma$
of its zero Levi and an imaginary exponent $\nu$. Fix a
`RelativeCorootFamily` of length $m=n+1$ for $S$. Its real roots on a
theta-stable Cartan are strongly orthogonal. The Cartan has the split
part of $S$. Write $D$ for the common kernel there of the real roots.
The family covers, up to sign, the Cartan roots trivial on $D$ and
vanishing at its compact vector $X$.

`RelativeCorootFamily.hasFineInductionSum_of_connectedKernel` gives
a fine sum of $2^m$ transformed inductions under these assumptions.

* The centralizer of $D$ is connected. This is `prefixCentralizer 0`.
* $X$ is a series vector of $\sigma$. Each coroot sign lies in the
  inducing zero Levi and has a nonzero eigenvector with the relative
  parity eigenvalue, counting negative coroot roots trivial on $D$.
* $\nu$ vanishes on each of the chosen coroots.
* Either the centralizer of $D$ is the whole ambient group or the
  complex dimension of the commutant of the original normalized
  induction is at most $2^m$.

`RelativeCorootFamily.HasConnectedKernelBound` combines the first and
last conditions, the two tests for lifting from the kernel centralizer.

`SeriesCartan.hasFineInductionSum_of_connectedKernel` states this for
the Cartan of the coefficient. There the regularity on the Levi roots
is part of the data. As in `CayleyCorootCoverage`, it suffices to check
that each negative coroot root trivial on $D$ is nonzero on $X$.
The signs are the central elements `realCorootSign`.

## Proof

Choose a coarsening $P$ with split part $D$. Its Levi is the indicated
centralizer, whose continuous projection onto the zero Levi is surjective.
Thus the zero Levi is connected. The version
`hasFineInductionSum_of_connectedZeroLevi` only uses this last
connectedness property and the same disjunction with $P$'s Levi.

Choose a chamber of $S$ whose closure contains the regular element of
$P$. The relative family gives a full family on the identity component
of the zero Levi of $P$ by `CayleyRelativeFamily`. The parity and series
vector transport by `CayleyRelativeDescent` and the inner exponent is
zero. Connectedness identifies the component coefficient with the
transported discrete series up to group equivalence. Apply
`CorootFamily.hasLimitSumAt` from `CayleyConnectedFamily`. It requires
no further connected centralizers.

For a connected group with a compact Cartan, a unitary coefficient and
an imaginary exponent, `hasFineInductionSum_of_componentLimitSum`
transports a common-parameter limit sum of the component induction back
to the group, preserving its length. It uses the identification with
the identity component, compact regularity of the parameter, and the
component induction isometry as in `CayleyComponentFamily`.

Finally `hasFineInductionSum_of_zeroLeviParabolic` lifts this sum using
the full Levi case or the commutant bound. The change of chamber
preserves the commutant dimension and transports the sum back to $S$.
