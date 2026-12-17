# Coefficient comparison by induction over Levi subgroups

`LeviCoefficientSystem` assigns linear and covering coefficients to every standard Levi shape and every finite set of places. It requires the arithmetic descent formulas for each shape for all sufficiently large sets. A `Compatible` series uses exactly this pair of coefficient families for its shape.

`OrbitalIdentities` is an analytic hypothesis for a shape $B$ with $k$ blocks. For each rational power class there is a fixed nonzero centralizer quotient measure whose orbital pushforward is finite on compact sets. For every ambient smooth anti-genuine test, `GeometricIdentity` requires the following for all sufficiently large sets of places where the test has the outside unit factorization.

* A finite family of compatible proper Levi series, fixed for this test, has strictly more than $k$ blocks in each term and matches with factor $n^k$.
* The top covering weight is anti-genuine and invariant under Levi conjugacy. On rational powers its class values vanish exactly where the corresponding orbital integrals of the restricted test vanish. The top linear class sum is summable. At primary roots with nonzero linear coefficient, the sum of the linear weights over independent block translations is $n^k$ times the covered class value at the power.
* The top linear sum plus the weighted proper linear sums equals $n^k$ times the analogous covered expression. Both sides use the same proper-term scalar factors, which may depend on the set of places.

`CoefficientDescent.eq_of_matchedIsolation` proves coefficient equality when the covered class weight isolates one power and the two top sums agree with the indicated scale. It groups the summable linear sum by power classes. A fibre with a nonzero summand has a primary root by descent. The primary fibre formula and translation invariance of the linear coefficient reduce the fibre sum to the given matching relation. Only the isolated fibre contributes. On the covering side, `LeviOrbitalWeight.onPowers` follows from the goodness criterion. Cancelling the nonzero value and the common scale gives the result.

`compare_step` uses `interpolate_leviPowerOrbitalIntegrals` to isolate a given power. A fixed test factors outside a sufficiently large set of places. The comparison for shapes with more blocks gives comparison of each proper series by `LeviSeries.comparison` on its fixed compact support. Taking one threshold for this finite family and cancelling its sums leaves the isolated top equality.

`comparison` inducts on $r-k$ to give pointwise eventual primary coefficient comparison under the first Mezo assumption, $r>1$, and the orbital identities for every shape. `compare_series` applies the result to any compatible matched series. This argument is an internal reduction of the geometric coefficient problem using fixed test supports. The analytic identities, matching and arithmetic descent remain hypotheses.
