# Proof: continuation and functional equation of cuspidal pairs

Module `Langlands.Global.Factors.CuspidalPairContinuationProof`. The theorem

```lean
theorem Langlands.Global.cuspidalPairContinuation :
    CuspidalPairContinuationStatement.{u, uQ}
```

proves `Langlands.Global.CuspidalPairContinuationStatement` (module
[`CuspidalPairCompletedEquationReduction`](CuspidalPairCompletedEquationReduction.md)) with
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
`T'`, `Td`, `Td'`. From these the statement defines, exactly as
`CuspidalPairCompletedEquationStatement` does, the archimedean L-products `infiniteL`,
`dualInfiniteL` and the archimedean ε-product `infiniteEpsilon`.

The conclusion is `c.ContinuationHolds S infiniteL dualInfiniteL infiniteEpsilon`: there are a
real `σ` and functions `Λ`, `Λd`, meromorphic on `ℂ`, such that

1. for every `s` with `Re s > σ` and all `p`, `pd`, if the finite Euler products
   `∏_v c.finiteL v s` and `∏_v c.finiteDualL v s` over the finite places converge
   (`HasProd`) to `p` and `pd`, then `Λ s = infiniteL s * p` and
   `Λd s = dualInfiniteL s * pd`;
2. off a discrete subset of `ℂ`,
   `Λ s = (∏_(v ∈ S) c.finiteEpsilon v s) * infiniteEpsilon s * Λd (1 - s)`.

Unlike `CuspidalPairCompletedEquationStatement`, the statement does not assert that the Euler
products converge on a right half-plane; the identification in item 1 is required only where
they converge.

## Proof as implemented

The proof is a single term:

```lean
cuspidalPairPartialGammaReduction cuspidalPairPartialGammaEquation
```

1. `Langlands.Global.cuspidalPairPartialGammaReduction` (module
   [`CuspidalPairPartialGammaReduction`](CuspidalPairPartialGammaReduction.md)) proves
   `CuspidalPairPartialGammaReductionStatement.{u, uQ}`, which is the implication
   `CuspidalPairPartialGammaEquationStatement.{u, uQ} → CuspidalPairContinuationStatement.{u, uQ}`.
   It introduces the binders of the target and applies the partial equation to the same data,
   without the factor choice `c`. This gives `σ` and meromorphic `Λ`, `Λd` that agree with
   `infiniteL` and `dualInfiniteL` times the Euler products over the places outside `S`, and
   that satisfy a functional equation with integral gamma factors at the places of `S`. The
   gamma factors it uses are the rational gamma expressions built from the local factors of
   `c` (its L-polynomials and ε-data at `v`). They are integral gamma factors of the actual
   local components (`FinitePairFactorChoice.isPadicSymmetricGammaFactor`, which uses the two
   contragredient hypotheses and the comparison
   `RankinSelberg.genericLanglandsPairEpsilonFactorComparison`). The local identity
   `FinitePairFactorChoice.eventually_finiteL_mul_gamma`,
   `c.finiteL v s * γ_v(s) = c.finiteEpsilon v s * c.finiteDualL v (1 - s)` off a discrete
   set, then lets `FinitePairFactorChoice.continuationHolds_of_partialGamma` multiply `Λ` and
   `Λd` by the L-factors of `c` at the places of `S`. The results are the witnesses of
   `c.ContinuationHolds`.
2. `Langlands.Global.cuspidalPairPartialGammaEquation` (module
   [`CuspidalPairPartialGammaEquationProof`](CuspidalPairPartialGammaEquationProof.md)) proves
   `CuspidalPairPartialGammaEquationStatement.{u, uQ}` with no hypothesis. This is the partial
   Rankin–Selberg functional equation with integral gamma factors at the places of `S`. Its
   proof applies `cuspidalPairPartialGammaGlobalReduction` to ten theorems of the global
   Rankin–Selberg theory of the namespace `Langlands.Global.RankinSelbergGlobal` (analytic
   properties, unfolding, Euler factorization, dual Euler factorization and the semi-local
   functional equation, in unequal and in equal ranks). That module's Markdown lists them.

The universe parameters of both terms are inferred from the expected type. The `lean_check`
inspection of `Langlands.Global.cuspidalPairContinuation` reports the level parameters `u`,
`uQ` and the axioms `propext`, `Classical.choice` and `Quot.sound` only.

## Sources

- J. W. Cogdell, *Analytic theory of L-functions for GL_n* (2004),
  `cogdell-2004-analytic-theory-gln`, SHA-256
  `8117f145869274324b12344dc83fa3289e3bd27c515b8d0d4a0211cd64174944`: Theorem 4.1 and its
  proof, printed pp. 219–220 (PDF pp. 222–223). There the partial L-function is restored at
  the places of `S`, and the local functional equations there give
  `L(s, π × π') = ε(s, π × π') L(1 - s, π̃ × π̃')`.
- J. Getz and H. Hahn, *An Introduction to Automorphic Representations* (2024),
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`: the functional
  equation of Theorem 11.7.1, printed p. 309 (PDF p. 320).

The target is these theorems in completed form, without the absolute convergence of the
Euler products. The split that isolates the convergence is described in
[`CuspidalPairCompletedEquationReduction.md`](CuspidalPairCompletedEquationReduction.md). The
normalizations and the correspondence between the clauses and these sources are described in
[`CuspidalPairFunctionalEquationStatement.md`](CuspidalPairFunctionalEquationStatement.md).
