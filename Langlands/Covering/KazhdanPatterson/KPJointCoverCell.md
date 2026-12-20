# A covering cutoff expansion from the complementary action

`kpQuotientConvolution.cutoff` applies `PeriodCells.cutoff` to convolution by a
continuous compactly supported test on a discrete quotient of a locally compact
group with compatible finite measure. The kernel theorem
`twistedKernelOperator_ae_eq` with the identity automorphism gives the
integral operator, since the twist acts by the identity. The descended kernel
is jointly continuous with integrable rows. Subtracting the cell diagonal of
any complementary operator therefore recovers the trace of the other summand
when that summand is trace class.

In the covering quotient model let $U$ identify the quotient $L^2$ with the
automorphic Hilbert space, and let $P$ project onto the genuine discrete
part. The ordinary cutoffs pull back to compact sets by properness, and
their omitted volumes agree by measure preservation. `finiteVolume` deduces
finite measure of the covering quotient from one such cutoff with finite
omitted volume. Second countability of the quotient gives a choice of
`PeriodCells`.

`cellRemainder` integrates the cell diagonal of $U^{-1}J(1-P)U$ over the
pulled back cutoff. In `cellRemainder_tendsto`, the sum of the two orthogonal
projections is the identity, so the other summand is $U^{-1}JPU$. Assuming
$JP$ is trace class, the preceding cutoff limit and unitary invariance of
trace identify the limit of the period minus the remainder with
$\operatorname{tr}(JP)$.

For a `JointCoverPresentation`, `spectralAsymptotic_of_cells` identifies $J$
from the empty-word test. It applies the same argument to every $W_l J$
since left multiplication preserves trace class on genuine discrete input.
The assumed `SpectralAsymptotic` with zero discrete term for the complementary
integrals, scaled by `jointMomentScale V l * z`, then gives the full covering
asymptotic with the prescribed discrete term. No convolution factorization of
$J$ is required. This result does not supply an expansion on the complement.
