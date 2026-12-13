# Cancellation on power fibres obstructs a genuine lift

`Langlands.KazhdanPatterson.kpMeticLocalComponentLiftObstruction` proves
`KPMeticLocalComponentLiftObstructionStatement`. Its local inputs include
the decomposition with sign-reversing permutations and the existence of
character densities near the identity. Its global input includes occurrence
of the irreducible quotient as a cuspidal component. The proof does not
construct an example with these properties.

## The local contradiction

`MeticObstruction.no_lift` allows the linear representation `τ` in the
character relation to be equivalent to the given representation `π`.
Equivariance transfers the character values in `IsKPCharacterLift` to `π`.
For regular semisimple `y` in the prescribed neighbourhood, choose `x`
with `xⁿ = y`. Write `w(t) = ε(x*/t*)`, using `kpTwistedStarLiftRatio`.

`MeticObstruction.cancel` restricts the finite-support sum in the lift
formula to the given finite fibre `S`. Inserting the decomposition of
`Δ(t)θπ(t)` and exchanging the two finite sums gives

$$
\sum_i \sum_{t\in S} u_i(t) w(t).
$$

For each `i`, reindexing by the corresponding permutation negates its
inner sum. Thus that sum vanishes over `ℂ`. Since `Δ(y)` is positive,
the lift formula forces the genuine character value at `x*` to be zero.
Every element above `y` differs from `x*` by a kernel element acting by
a scalar. Translation by that element and uniqueness of character values
therefore force the given density to vanish wherever it is prescribed
above such `y`.

`MeticObstruction.regular_ae` pushes Haar measure forward along the proper
surjective continuous projection of the cover. The resulting Haar measure
on the linear group gives full measure to the regular semisimple set by
`BaseChange.regularSemisimpleOpenConull`. Its inverse image thus has full
measure on the cover.

`MeticObstruction.exists_small_test` adapts the compact open projector
argument of `CharacterSeparation` to an arbitrary identity neighbourhood.
Take a nonzero vector and choose a compact open subgroup inside both an
open subgroup fixing it and the required neighbourhood, using van Dantzig's
theorem. The normalized indicator is supported there. Its trace equals the
trace of the identity on the fixed vectors by the Hecke corner formula.
This space is finite-dimensional by admissibility and contains the nonzero
vector, so the trace is nonzero.

Apply this construction to the intersection of the density neighbourhood
with the inverse image of the linear neighbourhood. The test times the
density is zero almost everywhere by the preceding vanishing argument.
The density formula now gives zero for the same trace, a contradiction.

## Application to components

The surjection and occurrence hypotheses give the old metic component
condition by precomposition, using `KPMeticComponentComparison`. Assume
`KPMeticLocalComponentLiftStatement` and instantiate it with these data.
It supplies a genuine lift of some irreducible `τ` satisfying the transported
component condition. The irreducible component comparison in the same
module gives an equivalence between `π` and `τ`. The local contradiction
applies to this equivalence. No implication from the old premise to
irreducibility of its metic witness is used.
