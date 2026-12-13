# Growth of completed pair factors

`HasRightStripNormalizedGrowth M Λ E` means that the quotient of $M$ by
`rankOneNormalizingScalar Λ E` agrees outside a closed discrete set with a
function of exponential growth on every right strip. It permits changing the
representative at isolated points where a meromorphic expression may be
assigned an exceptional value.

For `completedPairEpsilonProduct`, `norm_completedPairEpsilonProduct_eq`
uses the finite and archimedean norm identities of `CuspidalPairLeftLineBounds`
to show that its norm depends only on the real part. Since the product is
analytic, compactness of the real interval bounds this norm on the whole
vertical strip. This proves `hasStripExponentialGrowth_completedPairEpsilonProduct`
with exponential rate zero.

`hasRightQuotientGrowth_of_completedPair` concerns a pair of cuspidal
realizations trivial on the split centre. Assume a completion $\Lambda$ of
the given finite pair choice, its simple pole profile, boundedness on strips
away from the possible poles and the normalized growth condition above.
The real and complex block lists used for the completion and those used for
the epsilon product are separate arguments. The proof uses
`completedPair_analyticAt_and_ne_zero_of_one_lt_re` at two. The epsilon
product is an analytic unit, so `hasRightQuotientGrowth_of_rankOne` applies
with the strip estimate just proved. The resulting `HasRightQuotientGrowth M`
is the common denominator condition for the unnormalized coefficient.
