# Compact exhaustions for archimedean orbital quotients

Let $C_n$ be a compact exhaustion of the space downstairs in
`ArchTest.Space`. The inclusion `enlarge` from the stage with support
bound $K$ into that for $L\supseteq K$ is continuous because all its
word coordinates agree with those of the original test. Every compact
$K$ lies in some $C_n$. Thus `continuous_iff_exhaustion` reduces the
inductive limit test for continuity of a linear map to the stages
with bounds $C_n$, for locally convex targets with the indicated
real and complex scalar actions.

Assume the model is finite-dimensional, the group is weakly locally
compact and σ-compact, all fixed support stages are complete and each
orbital form on the test space is continuous. `testStages` then gives
the countable cover of `ArchContinuity`. It uses the uniformity, first
countability and other topological properties proved in `ArchStageTopology`.
Coverage follows from the compact support bound of each test.

`finalTo` applies the continuity criterion to this cover.
`finalTo_quotient` includes orbital quotients of real locally convex
test spaces with compatible complex scalar multiplication. Indeed,
the open projection sends convex neighborhoods of zero to convex
neighborhoods of zero, which gives `ArchOrbital.locallyConvex_quotient`.

The construction uses the inductive limit and quotient topologies in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.2, pp. 120–121.
