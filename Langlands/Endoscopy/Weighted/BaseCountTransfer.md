# Transfer of the unweighted base counts

Let $S\subseteq M$ be the endoscopic and original Levi root sets.
Use the local action through a homomorphism $f$ from the local quotient
to the finite group of the induction. The homomorphism can have proper
image. Fix a regular parameter $b$ on $S$ and a normalized model $Y$
for the induced datum at the base node $S$.

`RootInduction.CountTransfer` at exponent $r$ says that the following
two conditions hold, with $q$ the residue cardinality.

* The count `Y.stableCount b` with trivial coefficients is nonzero.
* The count `LocalLieFamily.baseCount` at the projected parameter on $M$,
  with the inverse-parameter character from `local_character`, is
  $q^r$ times `Y.stableCount b`.

Both counts use the stabilizer indices and `toReal` convention of
`BaseLeviCount`. The first condition is equivalent to the existence of
an integral conjugate in at least one rational class of the induced
family, given an invariant frame and a representative with specified
finite nonnegative integral order on $S$. This is
`stableCount_ne_zero_iff`, by `LocalMassSupport` and positivity of the
discriminant factor.

## Relation to the local scalar comparison

In `commonMass_iff_countTransfer`, assume the local face model statement,
an invariant frame, and orders $n$ on $S$ and $n+2r$ on $M$ for the two
products of root values of the same toral representative. Then the count
conditions are equivalent to existence of a nonzero common mass for the
original, induced and lower rows of a decomposed place.

The root bijection of an induced datum restricts to a bijection between
its base roots and $S$, preserving the product of their values. Thus
`mass_eq_baseCount_of_order` gives discriminant factors $\sqrt{q^{-n}}$
and $\sqrt{q^{-n-2r}}$ respectively. Their ratio is $q^r$. The argument
identifies the common mass with `Y.ordinary b` by the face comparisons
of `InducedBaseMass`. For necessity, the bottom node is admitted. When
bottom equals top, it provides a row in the induced diagram. Otherwise
it provides a lower row. For sufficiency, `commonMass_of_base` propagates
the single comparison to all the rows.

## Simple intersections

`commonMass_of_simple_counts` applies the reduced discriminant identity
and `IntegralRootOrders.cases_of_bound` to an integral parameter whose
invariant coordinates meet the reduced discriminant with order at most
one. The four triples of orders on $S,M,M^c$ have only three different
pairs on $S,M$. Thus it suffices to establish `CountTransfer` for the
actual orders $n,n+2r$ with $n+r\leq 1$.

| Orders on $S,M$ | Required multiplier |
| --- | --- |
| $0,0$ | $1$ |
| $1,1$ | $1$ |
| $0,2$ | $q$ |

This is a reduction of the base cases in Halleck-Dubé, Lemmas 16.20–16.22,
pp. 158–160, including (16.4.2). The count conditions themselves remain
hypotheses of the implication for simple intersections.
