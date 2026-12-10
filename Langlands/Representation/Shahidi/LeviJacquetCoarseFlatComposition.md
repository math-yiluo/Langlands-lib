# The fine integral in the ordered coarse exchange

`FirstPastPairRefinedMap` is the type of the intertwiner for the permutation
of the three fine blocks induced by exchanging \(A\) and \(BC\).

`firstPastPairCoarseFlatIntegral` compares the fine integral with the
composition of the ordered adjacent section maps and regrouping maps on
the common convergence domain.
It uses `firstPastPairFlatIntegral` for the two adjacent swaps and
`firstPastPair_coarseFlatIntegral_transport` to regard the length-two
integral as an integral on the refinement of \(A(BC)\). At the source,
regrouping identifies the two raw flat sections. At the target,
the same regrouping comparison turns the output in \(B(CA)\) into
the raw flat section of \((BC)A\).
