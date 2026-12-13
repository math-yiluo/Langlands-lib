# Trace vanishing and locally constant tests

`HasClassPowerLifts T` requires the following for an integer-valued test $T$
on a topological group. On each compact subset, for every sufficiently large
prime $p$ and each $n$, there exists a locally constant integer-valued class
function $U$ with $U(g^{p^n})=T(g)$ there. The bound on primes may depend on
the compact subset, while $U$ may also depend on $p,n$.

Suppose the group is second countable and the complex level algebra admits
matrix separation in sizes at most $d$. Take a family of finite-index
subgroups of the level shrinking to the identity along a nontrivial filter.
For each sufficiently large prime assume that the indices eventually avoid
that prime as a factor. For a locally constant $T$ with class power lifts,
`MatrixSeparation.cutoff_weights_eq_zero` gives vanishing of the integer
weighted sum of coefficients of a Hecke element whose traces vanish in all
matrix representations of sizes at most $d^2$. The weights are taken at a
fixed finite-index normal subgroup giving right invariance on the compact
sample region of the expansion.

Indeed, if the weighted sum is nonzero, `MatrixSeparation.exists_prime_reduction`
preserves its nonvanishing for new coefficients in some sufficiently large
prime characteristic, and a $p^n$-th power has zero cocentre class. Choose a
class power lift on the sample region. Its values in the new field are fixed
by Frobenius since they come from the integers. `LevelHeckeSampleLimit` then
gives eventual vanishing of the samples against the pulled back test. By
`LevelHeckeSampleWeights`, multiplying these samples by the fixed index
gives the nonzero weighted sum, a contradiction.

If the shrinking subgroups are themselves normal, one of them supplies the
fixed subgroup by compactness. Applying the weight formula over the complex
numbers and cancelling the fixed index gives eventual vanishing of the
complex samples in `MatrixSeparation.eventually_cutoff_zero`.
