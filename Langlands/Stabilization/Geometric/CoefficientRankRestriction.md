# Induction on the simultaneous coefficient system

Arthur, *A stable trace formula III*, §1, (1.4)–(1.5), uses smaller
derived dimension and the quasisplit inner form at equal derived
dimension in the global induction. In a simultaneous coefficient
system one needs to apply a comparison to a collection of groups
and levels together. Here the bound is on the groups alone, so no
level of a retained group is discarded.

## The restricted solution

`CoefficientSystem.throughRank n` keeps the settings of rank at most
`n`. Rank is twice the derived dimension with one added in the
nonquasisplit case. The strict decrease in `coefficientInduction`
ensures closure under the chosen auxiliary transfers. The original
invariant coefficients, transfers and `Inputs` restrict along
`rankIndex`. So do the central actions, since the next auxiliary
setting maps to the same setting in the full system.

`Resolved.throughRank` copies the lower coefficients, elliptic sets
and finiteness proofs from the original solution. The equations and
support properties therefore hold with the original proofs. The
restricted next setting gives the witness to closure of the cases.
`mem_throughRank` identifies these cases exactly with the original
ones satisfying the rank bound.

`RawFamilies.throughRank` retains the raw sources and their levels.
`FiniteExpansions.throughRank` uses the same finite-place trace data.
The Levi membership condition in the parabolic expansions follows
from `LeviInduction.proper`, which gives strictly smaller derived
dimension for every Levi occurring in those sums.

## Closing a simultaneous induction

`Resolved.comparison_by_rank` assumes a comparison on each bounded
system under `Descent.InductionHypothesis` for its members. The
hypothesis for a member refers to all quotient presentations whose
coefficient cases lie in the original system and whose groups
satisfy `Descent.InductionStep`. In the equal-dimensional case this
requires the quasisplit inner form of the given nonquasisplit group.

To compare a case of rank $n$, apply the step on the subsystem through
$n$. For every retained member, every group required by its induction
hypothesis has rank strictly less than $n$. Well-founded induction
therefore supplies the elliptic comparisons in that hypothesis. The
step returns both the unipotent and elliptic comparisons for the
original case. This argument uses the global induction only. The
local hypotheses (1.2)–(1.3) can enter the comparison step through
its local inputs.
