# A matched row detects transfer

The auxiliary central character in the local construction for Arthur,
*A stable trace formula III*, §3, pp. 28–30, (3.2′), is the pullback of
the source character divided by the factor ratio in `TransferCentre.full`.
This module derives its smoothness from the matching equation for tests
and the rational pair in `TransferCentre`. The field is nonarchimedean
local of characteristic zero.

For a pair $x$, `matchedRow` evaluates the transfer at its regular target
point. `matchedRow_interpolate` realizes any scalar $v$ on this row by a
source test supported in any prescribed open neighbourhood of the source
representatives in the row. Indeed, `LocalMatching.support_classes` gives
a transversal on the coefficient support. The given match supplies a
member $i$ of this transversal, with nonzero coefficient $a_i$. Prescribe
$v/a_i$ for the normalized orbital integral at $i$ and zero elsewhere on
the transversal. The orbits are separated and proper, the regular
discriminants are nonzero, and `Factors.centralizer_le_ker` gives
triviality of the twisting character on each centralizer. These are the
hypotheses for `orbitalInterpolation`. Evaluating the matching equation
on the resulting test leaves just $a_i(v/a_i)$.

Taking $v=1$ at the base pair proves `transfer_ne_zero`. The smoothness
criterion of `TransferCentre.smooth` now gives `smooth_full`. The argument
uses a row with a rational match throughout and asserts no nonvanishing
on empty rows.

The subgroup downstairs is central by surjectivity on rational points
and preservation of schematic centrality by the flat surjective quotient.
For a closed subgroup downstairs `compact_full` applies
`AuxiliaryHeight.compact_valuation_fibre` to the full preimage, giving
compact fibres for the upstairs valuation chart.
