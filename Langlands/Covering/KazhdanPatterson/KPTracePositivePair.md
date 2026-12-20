# Positive matching pairs from translated compact characters

`KPTracePositivePairStatement` concerns a trace place $p$ where $|n|=1$.
Suppose the linear representation has nonzero distribution character on a
translated power as in `EllipticTrace.IsTranslatedPower`. Then
`KPTracePlace.HasPositivePair` holds. A single pair matches for every scalar
character with open kernel using the central measures of the trace place.
Its normalized linear trace is strictly positive and every covering term has
nonnegative trace. Both inequalities use the order on complex numbers in
which a nonnegative number is real.

`kpTracePositivePair` uses the tame splitting of the Iwahori radical. On the
linear side take the sum of scalar translates of the character power, and on
the cover restrict the pullback of the original character to this splitting.
`kpCompactPowerMatch` gives the orbital relation. The determinant support
condition holds on the splitting, so `kpCentralMatching_of_orbital` gives
central matching. The covering test is multiplied by the positive Haar ratio
needed to change the resulting central measure to the fixed one.

The scalar character kills $\mu_n$, so the root sum multiplies the linear
trace by $n$. Together with the tame normalization this gives the positive
integer $n/\operatorname{kpCenterDegree}$ times the trace on the power.
`kpCompactCharacterDetection` gives strict positivity from the translated
trace. On the cover the test before rescaling is itself a character test on
the intersection with the preimage subgroup, giving nonnegativity by the
same criterion. This construction provides a sign constraint on proportional
local traces in a product comparison.
