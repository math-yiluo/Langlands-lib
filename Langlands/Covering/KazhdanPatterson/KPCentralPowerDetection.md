# Detecting unipotent coefficients among all central translates

The proof of Theorem A(ii) in Mezo, *Comparisons of general linear groups and
their metaplectic coverings II*, p. 571, isolates one unipotent class in a sum
over scalar translates. Here is a criterion for that step with explicit
quantifiers on the set of places. It applies to a single block of rank greater
than one under `KPMezoAssumptionOne`.

Use the index $P$ given by `centralPowerIndex B n Set.univ`. This takes distinct
power classes of scalar times nonidentity unipotent elements, with no condition
of integrality away from a specified set. For each $i$ write $x_i$ for its
chosen preimage. Fix a nonzero measure on the centralizer quotient of the
rational lift of $x_i^n$, with orbit pushforward finite on compact sets.
Write $O_i$ for its orbital integral. `HasOutsideUnit S f` is the pointwise
factorization from `KPOutsideUnitFactor` on every family of lifts.

Each nonidentity unipotent class $j$ defines an index `j.central n` in $P$.
Indeed, its semisimple part is the identity, which is primary and integral
everywhere, and taking the power preserves the class. By `linear_fiber` the
linear coefficient at the chosen preimage of this power equals the coefficient
at $j$ for any descent data.

`exists_central_dual_tests` interpolates on the entire index $P$ with target
the single-coordinate vector at `j.central n`. The resulting family of smooth
compactly supported anti-genuine tests is finite because $j$ ranges only over
nonidentity unipotent classes. The common bounds in `KPUnipotentDualTests`
and the outside factorization show that these same tests have the outside unit
for every sufficiently large finite set $S$.

Consequently, for each such $S$, assume coefficient descent, comparison on
supported nontrivial unipotent parts in centralizer algebras of dimension below
$r^2$, and the identity
$$
\sum_{i\in P}(b_i-a_{[x_i]}) z_i O_i(f)=0
$$
for all smooth compactly supported anti-genuine tests with the outside unit.
The complex normalizations $z_i$ must be nonzero at the embedded unipotent
indices. On each dual test the sum reduces to a single term, so the unipotent
coefficients agree. `eventually_compare_of_central_sum` then applies
`compare_of_smaller` to obtain $a_{[x]}=b_{[x^n]}$ for all primary $x$.
The coefficients and normalizations can depend on $S$. The measures are fixed
before choosing the tests. This deduction does not establish the distribution
identity or the comparison in smaller dimension.
