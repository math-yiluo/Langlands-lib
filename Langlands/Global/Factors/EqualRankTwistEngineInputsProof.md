# Proof: functional-equation inputs for determinant twists of equal-rank cuspidal pairs

Module `Langlands.Global.Factors.EqualRankTwistEngineInputsProof`. The theorem

```lean
theorem Langlands.Global.CuspidalPairFunctionalEquation.equalRankTwistEngineInputs :
    EqualRankTwistEngineInputsStatement.{u, uQ}
```

proves `Langlands.Global.CuspidalPairFunctionalEquation.EqualRankTwistEngineInputsStatement`
(module `Langlands.Global.Factors.CuspidalPairTwistEngineInputs`) with both universe
parameters free: `u` for the number field and `uQ` for the spectral presentations. No
hypothesis is added.

## The statement

The statement, whose definitions and conventions are on the
[page of its module](CuspidalPairTwistEngineInputs.md), says the following. Let `F` be a
number field with compact additive adelic quotient, `ψ` a nontrivial unitary additive
character of the adèles trivial on the diagonal copy of `F`, and `D` an
`AutomorphicTwistSetup ψ r r`: an actual cuspidal pair whose two realizations both have rank
`r + 1`, with their contragredients, spectral presentations, local pair data and
archimedean parameters. Then `D.HasEngineInputs` holds: for every determinant twist of the
first member of the pair by a Hecke character trivial at infinity there is a finite
exceptional set `S` of places such that, for every finite enlargement `B` of `S`, the
ordinary and dual partial L-functions are nonzero meromorphic functions, agree with their
Euler products omitting `B` and the infinite places on a common right half-plane, and
satisfy the functional equation with the gamma factors at `B` and at the infinite places.

## Proof as implemented

The proof is a single term:

```lean
equalRankTwistEngineInputs_of_semilocalEquation
  RankinSelbergGlobal.equalSemilocalEquation
```

1. `Langlands.Global.CuspidalPairFunctionalEquation.equalRankTwistEngineInputs_of_semilocalEquation`
   (module [`CuspidalPairTwistEngineInputs`](CuspidalPairTwistEngineInputs.md)) proves
   `EqualRankTwistEngineInputsFromSemilocalStatement.{u, uQ}`, the implication
   `EqualSemilocalEquationStatement.{u, uQ} → EqualRankTwistEngineInputsStatement.{u, uQ}`.
   From the semi-local equation it assembles the equal-rank package (`equalPackage`) with
   the Library's equal-rank global analytic, unfolding and ordinary and dual Euler
   factorization results. For each twist it chooses a finite set containing the exceptional
   places of the two presentations and their contragredients and the finite places where
   the additive character ramifies; the archimedean parameters still apply because the
   twisting character is trivial at infinity. The equal-rank partial equation with the
   integral gamma factors of the local pair data, the comparison of finite factors, the
   Satake bounds for Euler convergence and the engine adapter then give the inputs for every
   enlargement of that set. Its page describes this argument.
2. `Langlands.Global.RankinSelbergGlobal.equalSemilocalEquation`
   (module [`EqualSemilocalEquationProof`](../RankinSelberg/EqualSemilocalEquationProof.md))
   proves the premise `EqualSemilocalEquationStatement.{u, uQ}` without hypotheses: the
   semi-local functional equation of the equal-rank partial Whittaker integrals over the
   exceptional finite places and the infinite places. Its page describes that proof.

The universe parameters are inferred from the expected type. The `lean_check` inspection of
`equalRankTwistEngineInputs` reports the level parameters `u`, `uQ` and only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## Declarations

- `equalRankTwistEngineInputs : EqualRankTwistEngineInputsStatement.{u, uQ}` (theorem).

## Provenance

J. W. Cogdell, *Analytic theory of L-functions for GL_n*, in J. Bernstein and S. Gelbart
(eds.), *An Introduction to the Langlands Program* (2004): the equal-rank global integrals
and their Euler factorization, §2.3 and Theorem 2.2, pp. 209–211; the additive character of
the adelic quotient, §1, pp. 198–199; and the passage from the global and local integral
equations to the Rankin–Selberg functional equation in the proof of Theorem 4.1,
pp. 219–220. The route of the Lean proof is the composition of the two Library results
above; the pages of their modules describe their proofs and sources.
