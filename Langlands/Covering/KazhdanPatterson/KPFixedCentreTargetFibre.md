# The sum over the target fibre

This is the nonvanishing counterpart to `KPFixedCentreFibreZero`.
For an index $i$ and a place $w$, `kpFibreTrace` retains all indices
whose components away from $w$ are equivalent to those of $i$.
`kpFibreDistribution` sums their local traces at $w$, counting every
copy once. Finiteness of the support for each test in the full local
test space gives additivity and homogeneity of this sum.

`HasKPTypeComparison.targetSum` assumes irreducibility of the models and
the targets and one comparison at a pair $a,b$ of distinct places, for a
test $y$ at $b$. If $i$ matches the targets everywhere off $b$, the sum
on its fibre at $y$ is nonzero. Indeed `HasKPFiniteTestLists.isolate`
selects the target types away from $a,b$ while retaining the chosen tests
at $a,b$. The first auxiliary test forces matching at $a$. On the fibre
all factors away from $b$ therefore equal those of $i$ by equivalence.
Off the fibre the product vanishes. Hence the nonzero target product is
one common constant times the unweighted sum of the fibre traces.

For `HasKPTypeComparison.targetRay` suppose $a,b,w$ are distinct and $i$
matches everywhere off $w$. Assume a comparison at $a,b$ and, on a locus
$L$ at $w$, comparisons at $a,w$ for all tests supported there detecting
the target. At least one such test must exist. The first comparison gives
pointwise finiteness on the entire test space at $w$ by `finiteFibre`.
The other comparisons give nonvanishing of the sum wherever the target
is detected on $L$. Apply `HasKPTraceRay.of_detection` to the sum as a
single linear functional. This gives one nonzero scalar $c$ such that
for every test $t$ supported in $L$,

$$
 \sum_{j:\ \pi_{j,v}\simeq\rho_v\ (v\ne w)}
    \operatorname{tr}\pi_{j,w}(t)=c\operatorname{tr}\rho_w(t).
$$

The scalar is common even when the comparison data for individual tests
vary. The indexed representations and measures are held fixed throughout.
