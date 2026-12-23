# Proportional traces or a sequence with distinct exceptional types

This is an abstract consequence of the kind of finite-list selection in
`HasKPTypeTests.avoid`. Let $M(i,v)$ mean a match at $v$ and $E(v,i,j)$
mean equality of types there. Only symmetry and reflexivity of $E$ enter
the argument. Fix a finite set $Y$ of places and a distinguished place $w$.

`HasKPTraceRay` requires a test supported in the locus $L$ detecting the
first distribution and proportionality by a nonzero scalar on all tests
supported there. `of_detection` deduces proportionality when every test
on $L$ detecting the first distribution also detects the second. Subtract
from any test a multiple of a fixed detecting test to kill its second value.
Its first value must then vanish as well.

`HasKPTypeSequence` asks for a sequence of indices satisfying a given
predicate, matching outside $Y$ with the same match pattern everywhere.
At every missed place except $w$ the local types must be pairwise distinct.
`of_lists` assumes that for any finite list one can choose an eligible
index matching outside $Y$ and also at each place other than $w$ where
its type is on the list. Choose against all preceding indices at each step.
The pattern on $Y$ takes finitely many values, so an infinite subsequence
has constant pattern. The selection rule gives the required distinction.
If there is no missed place away from $w$, repetition is allowed.

`kpTraceRay_or_typeSequence` assumes this selection for each test on $L$
detecting the source distribution, with the selected index required to
satisfy $P$ and contribute a nonzero trace on the same test. There must be
some detecting test and at most one index satisfying both $P$ and $B$.
Then either one such index matches everywhere off $w$ and has proportional
trace on $L$, or one fixed detecting test sees a sequence as above satisfying
$P$ and failing $B$. Indeed, if a given list and test admit no selection
satisfying $B$, adjoining that list to all future lists gives the sequence.
Otherwise every test and list can select the same unique index. Listing
that very index forces matching away from $w$, and detection on every
source-detecting test proves proportionality.
