# Measured regular products for a joint infinite test

This is an auxiliary calculation for the stable sum of Arthur, *A stable
trace formula I. General expansions*, §1 (1.6), in the comparison of
Levi terms in §10, pp. 139–140. It uses the full orbital test spaces
of `LeviFullOrbit`.

`LeviMeasuredPlaces.JointTest` gives a pointwise factorization of a
full test into a local test at each finite place and one function on
the product of the infinite groups. The full test already satisfies
integrability on the indicated centralizer quotients. `infiniteIntegral`
uses the joint function on the product of the infinite centralizer
quotients with their chosen measures.

`JointTest.full` computes the full integral on each tuple. On a quotient
representative the orbit integrand factors by the given pointwise
identity. The quotient homeomorphism carries the full measure to the
product measure. The measure-preserving splitting of this product by
the predicate “finite place” separates the two blocks. The product
integral formula applies to these blocks and then to the finite factors,
where `local_value` gives the prescribed orbital values. The infinite
integral uses the Lean integral convention of zero for a nonintegrable
function. The formula asserts equality of values and gives no separate
integrability assertion for an infinite factor when another factor
vanishes.

`JointRatios` is the hypothesis that the measure ratios on allowed
tuples factor into finite ratios and one ratio depending on the joint
infinite pattern. `JointTest.values_eq` divides the individual values by
these ratios and uses the measured height restriction formula to obtain
the ordinary orbital array of the restricted test. Finally
`null_of_match` compares two such tests under regular normalization
when their normalized factor sums match at each regular stable class.
The scalar changes in the matching condition must multiply to one.
Both height restrictions must belong to the geometric test space.
