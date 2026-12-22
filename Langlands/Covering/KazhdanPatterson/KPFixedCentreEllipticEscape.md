# A finiteness criterion for eliminating exact exceptions

Fix a family of subspaces, a prescribed source and centre, and two distinct auxiliary places $b,w$. A member with exact exceptions at a set of places lifts everywhere else, fails to lift there and has a nonzero elliptic star value at each exception.

For a member $X$ missing only $b$, `doubleExceptions` consists of members missing precisely $b,w$ that share a local type with $X$ at $b$. Inspect these members at $w$. Keep $X$ if some member in this set lacks an elliptic component there or if its set of isotypic characters there is infinite for some choice of splitting and Haar measure. `HasFiniteExceptionalTypes` requires the members kept to have elliptic components and only finitely many isotypic characters at $b$ for each such choice at $b$.

`of_single` shows that it suffices to impose the last condition on all members missing only $b$. By `of_double` it also suffices that every set of double exceptions passes the test at $w$, since then the remaining family is empty. The bounds for different $X$ need not be uniform.

`HasCommonEllipticComparisons.lift` gives a member lifting everywhere under this criterion, a unitary centre, common comparisons with a distinct first place $a$, square-integrable sources at $b,w$ and the two free-place transfer hypotheses. The proof uses `HasFiniteEllipticTypes.avoiding` twice.

1. At $b$ choose a test detecting the target and killing the families kept above. `HasKPTypeComparison.select` gives a member $X$ detected there that matches away from $b$. In the absence of a full lift it misses $b$, and its nonzero trace supplies the required star value. Thus $X$ was discarded and its double exceptions satisfy the finite elliptic type condition at $w$.
2. Choose a test at $w$ detecting the target and killing those double exceptions. As $X$ matches at $a,w$ and misses $b$, `HasKPTypeComparison.variation` gives a member detected at $w$ that misses $w$ and agrees with $X$ off $w$. Equivalence at $b$ transfers the nonzero trace there. The two traces supply the star values, placing this member among the double exceptions annihilated by the second test, a contradiction.
