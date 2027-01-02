# Reading a local sample on an ordinary projection

`LeviFactorProjectionStatement` derives the dependence on ordinary
projections used in the separate-place comparison of stable sums. It is
an intermediate result for Arthur, *A stable trace formula I. General
expansions*, §1, pp. 16–22, (1.4), (1.6) and (1.7). It assumes
`LeviPlaceFactorsStatement` and `LeviFactorTransportStatement` together
with their stated inputs.

Fix a `PlaceIntegral` $D$ and two Haar families $P,Q$. At a place $s$,
`FactorAt` requires a point $p$ of the local multiple group to have the
component index obtained by localizing the specified global component
$i$, and requires `NormalizedFactor` at its point coordinate. `AgreesAt`
means that whenever two global components describe *the same point* of
the local multiple group, their normalized factor predicates agree for
every scalar. This holds if localization is injective on component indices.

Let $t$ be the array in any `SampleProfile` for regular stable classes
$\delta,\epsilon$ and the given basis ratios. Write $p_s(b)$ for the
ordinary projection of the source orbit $b$ at the corresponding source
place.

* For each $b$ there is one global component $i$ such that at every
  $s$ and every $p\in p_s(b)$, the condition `FactorAt` for $i,p,u$
  holds exactly when $u=t(b,s)$.
* At a place satisfying `AgreesAt`, the same equivalence holds with
  existence of a global component in place of the specified $i$.
  Consequently $p_s(b)=p_s(c)$ implies $t(b,s)=t(c,s)$.

The second conclusion supplies the projection hypothesis of
`LeviSampleComparisonStatement` when agreement holds at each place.
Constancy across distinct ordinary projections is a further question.
