# Reduction of the two germ expansions

`Langlands.Stabilization.Ordinary.Local.germCancellation` proves
[`GermCancellationStatement`](GermCancellation.md) by pairing the two
finite calculations below. They implement the cancellations in Arthur,
*A stable trace formula III. Proof of the main theorems*, §3, pp. 30–31
and 35–36. The comparison, support and vanishing inputs are hypotheses
as specified in the statement.

## The ordinary difference

`ordinaryGermCancellation` first kills each summand with Levi index
$l\ne m$. At an intermediate Levi the germ comparison and equality of
the coefficients cancel the two products. At the ambient group the
coefficients agree. If the semisimple part is central and the index lies
outside the elliptic subset, the common coefficient vanishes. In the
remaining cases use the germ equality supplied by descent or by the
elliptic comparison.

At $m$ the germ comparison holds because $m$ is proper. Outside the
rational fibre the common germ vanishes. `Filter.eventually_all`
combines these assertions over finite index sets, so the remainder of the
proof takes place at a single argument satisfying all of them. Isolate
$m$ with `Finset.sum_eq_single`, factor the common germ out of each
difference, and restrict the sum using `Finset.sum_subset`.

## The stable expansion

`stableGermCancellation` kills each product in the ambient sum. For a
maximal datum and a stable index the test is unstable and the coefficient
vanishes. For all other pairs the germ vanishes by descent away from the
centre, and by elliptic support at central elliptic indices. At the
remaining central indices parabolic vanishing kills the coefficient.
Again `Filter.eventually_all` gives a common neighbourhood.

For a proper Levi different from $m$, the coefficient at any nonprincipal
datum vanishes. A principal datum implies maximality of the initial datum,
so stability kills its coefficient on the unstable test. Thus only $m$
remains. A second application of `Finset.sum_eq_single` isolates its
unique datum, whose weight is one. Both proofs retain the full remaining
linear combination at $m$.
