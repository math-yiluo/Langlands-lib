# Proof: the completed Rankin–Selberg functional equation of cuspidal pairs

Module `Langlands.Global.Factors.CuspidalPairCompletedEquationProof`. The theorem

```lean
theorem Langlands.Global.cuspidalPairCompletedEquation :
    CuspidalPairCompletedEquationStatement.{u, uQ}
```

proves `Langlands.Global.CuspidalPairCompletedEquationStatement` (module
[`CuspidalPairFunctionalEquationReduction`](CuspidalPairFunctionalEquationReduction.md)) with
both universe parameters free: `u` for the number field and `uQ` for the spectral
presentations. Its type is exactly the statement; no hypothesis is added.

## The statement

Let `F` be a number field with compact adele quotient and `ψ` a nontrivial unitary additive
character of the adeles trivial on `F`. Let `T`, `T'` be actual cuspidal realizations of
ranks `r + 1`, `t + 1`, with realizations `Td`, `Td'` contragredient to them, and let `P`,
`P'`, `Pd`, `Pd'` be spectral presentations of the four whose finite components are
irreducible and admissible. Let `S` be a finite set of finite places containing the four
exceptional sets with `FunctionalEquationComparison.FiniteAdditiveSupport ψ S`, let `c` be a
finite factor choice (`FinitePairFactorChoice`) with `c.IsUnramifiedOutside S`, and fix
archimedean additive components `aR`, `aC` of `ψ` and archimedean parameter lists of `T`,
`T'`, `Td`, `Td'`. From these the statement defines the archimedean factors

* `infiniteL s`, the product over the real places of the inverse denominators of
  `realPairLFactor (dR v) (dR' v)` times the product over the complex places of those of
  `complexPairLFactor (dC v) (dC' v)`;
* `dualInfiniteL s`, the same for the parameter lists of `Td`, `Td'`;
* `infiniteEpsilon s`, the product of `realPairEpsilon` and `complexPairEpsilon` at the
  infinite places, with the additive components `aR v`, `aC v`.

The conclusion is `c.CompletedEquationHolds S infiniteL dualInfiniteL infiniteEpsilon`: there
are a real `σ` and functions `Λ`, `Λd`, meromorphic on `ℂ`, such that for `Re s > σ` the
sums `∑_v ‖c.finiteL v s - 1‖` and `∑_v ‖c.finiteDualL v s - 1‖` over the finite places
converge (absolute convergence of the Euler products), the finite Euler products
`∏_v c.finiteL v s` and `∏_v c.finiteDualL v s` converge (`HasProd`) to values `p`, `pd`,
and `Λ s = infiniteL s * p`, `Λd s = dualInfiniteL s * pd`; and off a discrete subset of `ℂ`
`Λ s = (∏_(v ∈ S) c.finiteEpsilon v s) * infiniteEpsilon s * Λd (1 - s)`.

## Proof as implemented

The proof is a single term:

```lean
cuspidalPairCompletedEquation_of_satakeBound_of_partialGamma
  (cuspidalSatakeBoundReduction Automorphic.OperatorRealization.irreducibleCentralCharacter)
  cuspidalPairPartialGammaEquation
```

1. `Langlands.Global.cuspidalPairCompletedEquation_of_satakeBound_of_partialGamma` (module
   [`CuspidalPairPartialGammaReduction`](CuspidalPairPartialGammaReduction.md)) proves that
   `CuspidalSatakeBoundStatement.{u, uQ}` and
   `CuspidalPairPartialGammaEquationStatement.{u, uQ}` together imply the target. It composes
   two reductions:
   - `cuspidalPairPartialGammaReduction` (same module) derives
     `CuspidalPairContinuationStatement` from the partial equation. For a factor choice `c`
     unramified outside `S` it applies the partial equation to the additive components
     `c.additive`, the self-dual measures `c.measure` and the rational gamma expressions of
     the local factors of `c`. These expressions are integral gamma factors of the actual
     local components at `v ∈ S`
     (`FinitePairFactorChoice.isPadicSymmetricGammaFactor`, which uses the two
     contragredient hypotheses and the comparison
     `RankinSelberg.genericLanglandsPairEpsilonFactorComparison`). The local identity
     `FinitePairFactorChoice.eventually_finiteL_mul_gamma` turns the gamma factors into the
     finite ε-factors of `c` and restores the L-factors at the places of `S`
     (`FinitePairFactorChoice.continuationHolds_of_partialGamma`).
   - `cuspidalPairCompletedEquationReduction` (module
     [`CuspidalPairCompletedEquationReduction`](CuspidalPairCompletedEquationReduction.md))
     derives the target from `CuspidalSatakeBoundStatement` and
     `CuspidalPairContinuationStatement`. The Satake bounds of `P`, `P'`, `Pd`, `Pd'` give
     absolute summability of `‖c.finiteL v s - 1‖` and `‖c.finiteDualL v s - 1‖` on a right
     half-plane (`FinitePairFactorChoice.summable_of_hasSatakeBound`), hence convergence of
     both Euler products there (`FinitePairFactorChoice.completedEquationHolds_of_continuationHolds`).
2. `Langlands.Global.cuspidalSatakeBoundReduction` (module
   [`CuspidalSatakeBoundReduction`](CuspidalSatakeBoundReduction.md)) proves
   `OperatorRealization.IrreducibleCentralCharacterStatement.{u} →
   CuspidalSatakeBoundStatement.{u, uQ}`. Its premise is
   `Langlands.Automorphic.OperatorRealization.irreducibleCentralCharacter` (module
   [`IrreducibleCentralCharacterProof`](../../Automorphic/IrreducibleCentralCharacterProof.md)):
   every irreducible operator realization has a central character.
3. `Langlands.Global.cuspidalPairPartialGammaEquation` (module
   [`CuspidalPairPartialGammaEquationProof`](CuspidalPairPartialGammaEquationProof.md)) proves
   `CuspidalPairPartialGammaEquationStatement.{u, uQ}`, the partial Rankin–Selberg
   functional equation with integral gamma factors at the places of `S`. It applies
   `cuspidalPairPartialGammaGlobalReduction` to the ten theorems of the global
   Rankin–Selberg theory of the namespace `Langlands.Global.RankinSelbergGlobal` (analytic
   properties, unfolding, Euler factorization, dual Euler factorization and the semi-local
   functional equation, in unequal and in equal ranks); its page lists them.

The universe parameters of the three terms are inferred from the expected type. The
`lean_check` inspection of `Langlands.Global.cuspidalPairCompletedEquation` reports the level
parameters `u`, `uQ` and the axioms `propext`, `Classical.choice` and `Quot.sound` only.

## Sources

- J. W. Cogdell, *Analytic theory of L-functions for GL_n* (2004),
  `cogdell-2004-analytic-theory-gln`, SHA-256
  `8117f145869274324b12344dc83fa3289e3bd27c515b8d0d4a0211cd64174944`: Theorem 4.1 and its
  proof, printed pp. 219–220 (PDF pp. 222–223). The partial L-function is restored at the
  places of `S` and the local functional equations there give
  `L(s, π × π') = ε(s, π × π') L(1 - s, π̃ × π̃')`.
- J. Getz and H. Hahn, *An Introduction to Automorphic Representations* (2024),
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`: the Euler product
  (11.23) and the ε-product (11.24), printed p. 308 (PDF p. 319), and the functional
  equation of Theorem 11.7.1, printed p. 309 (PDF p. 320).

The normalizations of the statement, and the correspondence between its clauses and these
sources, are described in
[`CuspidalPairFunctionalEquationStatement.md`](CuspidalPairFunctionalEquationStatement.md).
