# Compatibility of division levels under restriction of scalars

For a division adele over the CM field $F$, `divisionBlock D q` is the
component at the rational prime $q$ after restriction of scalars.
`divisionPrimeBelow E` sends a finite place of $F$ to its rational prime
via the totally real field $E$.

Suppose $U$ is a uniformly integral system of subgroups over $F$ and each
adele belongs to $U$ at almost every finite place. Then
`exists_compatibleDivisionLevels` gives a finite set of rational primes
$t_0$ such that for every finite $t$ containing $t_0$, every $q$ outside
$t$ and every division adele $x$, the rational block of $x$ belongs to
`divisionGoodLevels D` at $q$ exactly when all components over $q$ belong
to the corresponding $U_w$. The set $t_0$ is independent of $x$.

## Origin and proof

This supplies the level hypothesis of `isAdelicFactorization_regroupDivisionTest_iff`.
The local equivalences in `finiteDivisionFactors_atPlace` detect equality
of blocks by equality at all CM places above the prime (`divisionBlock_eq_iff`).

`eventually_divisionBlock_mem_iff` allows any rational system $V$ satisfying
the analogous integrality and eventual membership assumptions. Choose an
adele $X_q$ for each prime, taking a counterexample whenever one exists.
Form one rational adele by retaining the block of $X_q$ whenever it lies
in $V_q$ and using the identity otherwise. Uniform integrality supplies
this adele via `IsUniformlyIntegral.compactProductLift`. After transport
to $F$, its exceptional places for $U$ lie over a finite set of primes.
Outside this set, equality of blocks gives the forward implication for $X_q$.
For the converse, at each CM place $w$ retain the component of $X_q$ if
it belongs to $U_w$, with $q$ the prime below $w$. The resulting adele
over $F$ transports to a rational adele lying in $V_q$ almost everywhere.
Whenever all the components over $q$ were retained, its block agrees with
that of $X_q$. Thus both implications hold almost everywhere for the chosen
family, excluding any counterexamples there. Finally apply
`isUniformlyIntegral_divisionGoodLevels` and `eventually_atPlace_mem_divisionGoodLevels`.
