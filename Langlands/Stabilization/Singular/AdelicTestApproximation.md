# Determining adelic distributions by product tests

`AdelicTestApproximationStatement` is a density step for Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §§9.1–9.3 on pp. 391–393, including (9.3.1). The issue is that a test on the whole adelic group can have joint dependence on the infinite places.

Let $F$ be a number field and $G$ an affine group scheme locally of finite type. Use its canonical point topologies and fix `AdelicHaarFactors` at a finite level $S$. These specify local Haar measures and open subgroups $U_v$ compact of volume one off $S$, with uniform integrality and openness of the adelic unit conditions away from any finite set. `IsLevelProduct` at $T$ means a single product with continuous compactly supported local factors on $T$ and the indicators of $U_v$ elsewhere.

For each smooth compactly supported adelic test in the sense of `IsAdelicTestFunction` and all sufficiently large finite sets $T$ there is a compact set $K$ such that the test belongs to the uniform closure of the complex span of level $T$ products supported in $K$. The closure is taken in `orbitalStage`, the supremum norm space of continuous functions vanishing outside $K$. Both the test and $T$ may affect $K$.

Consequently, suppose two complex-valued operations on functions restrict to continuous linear maps on every such compact support space. If they agree on all `IsLevelProduct` functions at every sufficiently large level, they agree on every `IsAdelicTestFunction`. This criterion uses continuous product tests and does not require their factors to be smooth.
