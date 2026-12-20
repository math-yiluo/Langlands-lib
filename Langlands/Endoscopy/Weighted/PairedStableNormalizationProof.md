# Proof of simultaneous normalization in the two stable recursions

`pairedStableNormalization` proves
[PairedStableNormalizationStatement](PairedStableNormalization.md). It
first proves two facts about a single `TorusLieTower` over a torus $T$
with a character chart $e$. Both apply
[`torusLieMeasure`](TorusLieMeasureProof.md) at every node, using the
Hausdorff, regularity and right-invariance fields of the tower.

## Uniqueness of the evaluation

Fix a Haar measure $dt$ on $T(F)$. At every node `torusLieMeasure` gives
a unique family of stabilizer and quotient measures induced by $dt$.
Choose these families and compute the stable values from them. This gives
a vector that the tower evaluates to at $dt$. In any other evaluation the
families of measures agree with the chosen ones node by node by the
uniqueness clause. Function extensionality then gives equality of the two
vectors of stable values. This proves `TorusLieTower.evaluates_unique`.

## Rescaling the evaluation

Let $a>0$. Suppose the tower evaluates to $z$ at $dt$ and to $y$ at
$a\,dt$, through families $m$ and $n$. The scaling clause of
`torusLieMeasure` gives $n.dt_c=a\,m.dt_c$ at every node and class.
The second part of [`stableMeasure`](StableMeasureProof.md) then gives
$y_x=a^{-1}z_x$ at every node $x$. This includes the subtractions in the
stable recursion. This proves `TorusLieTower.evaluates_scale`.

## The paired statement

Assume `GoodPrime` and `CompatibleTori`. The first two conclusions are
`evaluates_unique` for the two towers. Take the reduction measures
$dt_0,du_0$ given by [`reductionHaar`](ReductionHaarProof.md) in the
charts $e$ and $d$, and let $z_0,y_0$ be the evaluations of the two
towers at them. By [`pairedReductionHaar`](PairedReductionHaarProof.md),
$dt_0$ and $du_0$ satisfy `PairedHaar`. Every pair $dt,du$ satisfying
`PairedHaar` is $a\,dt_0,a\,du_0$ for a common $a>0$.

Now let $z,y$ be evaluations at such $dt,du$. Applying
`evaluates_scale` to each tower gives
$$
 z_x=a^{-1}(z_0)_x,\qquad y_{x'}=a^{-1}(y_0)_{x'} .
$$
For any complex $C$, substitute these and commute $a^{-1}$ past $C$.
The factor $a^{-1}$ is nonzero, so cancelling it gives
$z_x=C\,y_{x'}$ if and only if $(z_0)_x=C\,(y_0)_{x'}$.

## Universe parameters

The statement leaves the universes of the two based root data and of the
two towers implicit, and Lean orders such generated universe names as
strings ($u_1, u_{10}, \dots, u_{19}, u_2, u_{20}, u_3,\dots$). The theorem
lists the same names explicitly in this order and fixes them in its
binders. Its type is therefore the statement with the statement's own
universe parameters, not a permutation of them. The universe declarations
for the auxiliary lemmas are local to the namespace `TorusLieTower`.
