# Isolating the Jordan periods in the geometric comparison

For a finite set of rational classes $L$, `jordanIndices` consists of the $a\in K^\times$ for which the class of $aI_2 n(1)$ belongs to $L$. In characteristic zero the rank-two Jordan classification gives a bijection to `nonscalarSingularClasses L`. The identity `sum_nonscalarSingularClasses` implements this reindexing.

For a number field, `ordinaryJordanPeriod` and `coverJordanPeriod` are finite sums over these eigenvalues for the respective supports `ordinaryClasses` and `coveringClasses`. The summands are the original class periods on the specified window $A$ in the ordinary rational quotient. Applying `sum_singularClasses` and the reindexing splits each singular period as the sum of its scalar and Jordan parts.

Write $P$ and $\widetilde P$ for the ordinary and covering periods, with subscripts $J$ and $s$ denoting Jordan and scalar parts. The quantity `periodDifferenceWithoutJordan` is
$$
 P(A)-n\widetilde P(A)-\big(P_J(A)-n\widetilde P_J(A)\big).
$$
It equals `semisimplePeriodDifference` plus $P_s(A)-n\widetilde P_s(A)$. The theorem `tendsto_periodDifferenceWithoutJordan` gives the same slope and limiting constant as `tendsto_semisimplePeriodDifference` for translated split cutoff windows, for every sufficiently large finite set of finite places and every associated choice of orbital evaluation data. It assumes a joint split pair, matching of the split scalar terms and of central values, finite Schwartz data, and a finite set outside which the finite places are tame, along with the measure and cutoff hypotheses of the regular comparison.

Indeed `kpJointSplitPair.scalar_value` identifies the value at the lift of each rational scalar power with the ordinary scalar value. The covering test is anti-genuine. Right invariance follows from quotient measure compatibility, and the windows are compact and exhaust the quotient. Thus `tendsto_scalarPeriodDifference` makes the added term tend to zero. This argument leaves both Jordan periods explicit.
