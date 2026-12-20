# The ordinary remainder under compact exhaustion

In rank two, after removing the regular split classes and the roots of regular elliptic powers, the ordinary remainder still includes regular classes. `ordinaryRemainderPeriod_eq` partitions it as the sum of `ordinarySingularPeriod` and the periods indexed by `ellipticSingularRoots`. The first sum uses every class in the finite ordinary support that fails regular semisimplicity. The second uses the regular nonsplit classes there whose $n$th powers fail regular semisimplicity.

The partition follows from `ordinaryRemainder_iff` and two observations. A singular class cannot be represented by a split pair with distinct entries, and its power cannot be regular by `rankTwo_regular_of_power`.

For a regular class, `ordinaryRegularTerm` uses a chosen rational representative and compatible geometric measures for the given Haar measure on the determinant norm one group. Its extension by zero to singular classes is a convention. For a nonsplit regular class the representative is elliptic, so the rational centralizer quotient is compact. The conjugacy orbit is closed. The class exhaustion theorem therefore gives this geometric term as the limit of the class period along any countably generated filter of compact windows eventually containing each point, provided the quotient and Haar measures are compatible with counting measure. `tendsto_ordinaryRemainderPeriod_sub_singular` adds these limits over the finite set of elliptic roots of singular powers. It makes no assertion of cancellation for these terms.

This is a decomposition of the ordinary periods from `KPRankTwoEllipticPeriodBalance` using the rank two classification in `KPRankTwoRemainderClasses` and the integration result in `KPRankTwoClassExhaustion`.
