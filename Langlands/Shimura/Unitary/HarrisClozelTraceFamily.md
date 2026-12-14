# A common trace multiplier for matched tests

`IsMatchingAt` expresses stable matching at one rational place for every regular
rational unitary element, every local point of its twisted norm fibre and every
system of representatives and conjugators in the local identity.

* `isMatchingAt_finite` assembles such matching at a rational prime from stable
  matching on each factor over it. The measures are transported product measures
  and the tests are products in the same coordinates.
* `isMatchingAt_real` uses association in the signature charts for all real
  embeddings of the totally real field, again with transported product measures.

`exists_trace_multiplier` fixes the reductive groups, a finite set $T$ of rational
places containing `divisionBadPlaces D`, and two collections of local measures
which are Haar at the places of $T$. It produces a nonzero complex number $c$
such that

$$
\operatorname{tr}(R(\varphi)I_\theta)=c\operatorname{tr}(r(f))
$$

for every pair of integrable adelic tests with the following properties. They
factor over the rational places with the prescribed good levels outside $T$ and
satisfy `IsMatchingAt` at each place of $T$. The division test also factors over
$F$ and has regular twisted norm support in a finite central simple algebra chart. Its real
factors satisfy the association and distinguished elliptic conditions. The
signature charts satisfy the rank or compact-place condition, and the group
is quasi-split at the nonsplit finite places. All contributing unitary points
must be regular.

## Origin and proof

The local results specialize the product theorems in `HarrisClozelRationalPlaceProduct`
and `HarrisClozelRealPlaceMatching`, using `isRealFactorStableMatching_of_isAssociated`
for the latter. For the common multiplier, the compactness, openness and uniform
integrality properties of the good levels give two `AdelicHaarFactors` by
`ofLocalMeasures`. Their local measures agree with the prescribed ones on $T$.
Take half of `fibreWeightConstant` for these two factorizations. This is nonzero
and independent of the tests. Restricting `IsMatchingAt` to regular unitary
twisted norms yields `HasPlaceMatching`, so the scaled identity from
`HarrisClozelLocalTrace` applies.
