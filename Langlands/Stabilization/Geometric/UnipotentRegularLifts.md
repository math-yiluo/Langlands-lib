# Coherent product lifts and agreement on original tests

The stable comparison in Arthur, *A stable trace formula I. General
expansions*, §1 (1.4) and (1.6), uses a common normalization on each
regular stable class. This calculation applies that convention to the
original tests in the Levi comparison of §10, pp. 139–140.

`FactorChoice.Coherent` compares local points by geometric conjugacy
before quotienting by the central torus. To obtain such choices, start
with a family of stable lifts. For each local ordinary orbit choose a
global class above it. Its lift is strongly regular there. Coverage of
the measured local indices gives an index representing exactly this
point. The geometric conjugacy assertions follow from those of the
initial lifts. This proves `coherent_exists` for the points and does
not prescribe the normalization of the resulting measures.

`productLifts` combines the selected local representatives separately
for every ordinary class. The tuple belongs to the class, lies in the
height domain and is geometrically conjugate at each place to the
tuples of the other classes. Equip its centralizer quotient with the
product measure transported to that domain. `productLifts_value` then
identifies the restricted integral with the full one.

For a `JointTest`, `integral_sum` reindexes the lifts by the finite
factors and joint infinite patterns and applies the full product
integral formula. `stable_sum` assumes the common ratio normalization
on these particular product lifts. It equates the two sums of lift
integrals by local matching, writes each as a common nonzero scalar
times the corresponding stable sum and cancels that scalar. This
argument needs no factorization of separately chosen measure ratios.

`OriginalTest.agree_of_products` uses this identity on every regular
stable class of a common presentation. Its hypotheses specify two
tensor changes, the full tests restricting to their pullbacks, a regular
normalization, and coherent choices with the common ratio and matching
of the finite and joint infinite sums. The regular stable kernel then
gives agreement of the pulled tests modulo stable nullity.
