# The product limit in transfer factor descent

James Arthur, *A stable trace formula II. Global descent formulas*, §4,
(4.1) and the proof of Lemma 4.2, pp. 55–56, use a product of local limits
of the quotient of regular factors. This module gives the construction
on the simultaneous Jordan slice, under explicit hypotheses on functions
extending the quotients.

`LocalQuotients` records functions on local descendant points. Each is
constant on stable classes modulo the central torus, continuous at the
identity of the specified component and equal there and on its derived
group. This captures the properties needed from a locally constant germ at
a finite place or from a multiplier through the abelianization at infinity,
when extended with those properties to the indicated domains. The group and
central data are those on which the multiplier is to act. No extension or
regular transfer identity is asserted by the definition.

`multiplier` takes the product on tuples, yielding a `SliceMultiplier` with
scalar `limit`, the product of the values at one. Each coordinate of a
regular sample tends to one by the subspace and product topologies on the
height domain. `tendsto` applies the finite product limit theorem.
`identify` pulls back this result along any family tending to the regular
germ. Given the multiplicative comparison along the family and eventual
nonvanishing of the denominator, uniqueness of limits for the quotient
identifies its limit with the scalar. The filter must be nontrivial.
