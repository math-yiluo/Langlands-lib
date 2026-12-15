# A character criterion for cyclic unit matching in rank one

`KPTameCyclicRankOneCharacter` concerns a cyclic extension of characteristic
zero nonarchimedean local fields with compatible valuations and module
topology. Fix a continuous norm-kernel character, a basis, a nonzero sign
eigenvector and Haar measures. Suppose the unit tests match at some
$\delta\in\mathrm{GL}_1(\mathcal O_E)$ whose restriction is regular semisimple.
Then there exists a multiplicative character $\chi$ of $\mathrm{GL}_1(E)$ with
values in $\mathbb C^\times$ such that matching at any other such regular
unit $x$ is equivalent to $\chi(x)=\chi(\delta)$. No continuity or uniqueness
of $\chi$ is asserted.

The proof `kpTameCyclicRankOneCharacter` uses
`cyclicInductionTransferApproximation` with the unit test over $F$ and the
zero test over $E$. On each open cutoff the approximant's value times the
nonzero quotient mass is the transferred orbital integral, so the sequence
stabilizes locally there. The approximants vanish off the units by
`kpUnit_match_off_zero` on each cutoff and orbital vanishing outside it.

If all discrete series traces tend to zero, take the trivial character.
Otherwise take the character of one irreducible discrete series whose traces
do not tend to zero. Every such discrete series has a generic lift by
`cyclicInductionDiscreteSeriesLift`, and convergence in the approximation
theorem forces the corresponding twisted unit trace to be nonzero.
`kpTameCyclicUnitTraceUnique` gives agreement of the scalar actions on units.
Applying `cyclicInductionRankOneStabilization` to translation by
$x\delta^{-1}$ now gives the stabilized value $\chi((x\delta^{-1})^{-1})$
at $x$, since the stabilized value at $\delta$ is one. This equals one
exactly under the stated character condition.
