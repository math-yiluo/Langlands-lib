# Proof: the completed global Rankin–Selberg functional equation of cuspidal pairs

Module `Langlands.Global.Factors.CuspidalPairGlobalFunctionalEquationProof`. The theorem

```lean
theorem Langlands.Global.cuspidalPairGlobalFunctionalEquation :
    CuspidalPairGlobalFunctionalEquationStatement.{u, uQ}
```

proves `Langlands.Global.CuspidalPairGlobalFunctionalEquationStatement` (module
[`CuspidalPairFunctionalEquationStatement`](CuspidalPairFunctionalEquationStatement.md)).
Its type is exactly the statement. The two universe parameters are arbitrary and
independent: `u` for the number field and `uQ` for the spectral presentations. The
theorem adds no hypothesis.

## The statement

Let `F` be a number field with `[CompactSpace (AdeleQuotient F)]` and `ψ` a nontrivial
unitary additive character of the adeles that is trivial on `F`. Let `T`, `T'` be actual
cuspidal realizations of `GL_(r+1)` and `GL_(t+1)`, and `Td`, `Td'` realizations with
`IsContragredientOf Td.realization T.realization` and
`IsContragredientOf Td'.realization T'.realization`. Let `P`, `P'`, `Pd`, `Pd'` be spectral
presentations of the four whose finite components are irreducible and admissible. The
statement asserts two things.

1. **Existence of the local data.** A `FinitePairFactorChoice` exists. At every real place
   `ψ` has an additive component (`IsRealAdditiveComponent`) and each of `T`, `T'`, `Td`,
   `Td'` has a real-place parameter (`OperatorRealization.HasRealPlaceParameter`). At every
   complex place the same holds with `IsComplexAdditiveComponent` and
   `HasComplexPlaceParameter`.
2. **One exceptional set and the completed equation.** There is a finite set `S` of finite
   places containing `P.exceptional`, `P'.exceptional`, `Pd.exceptional` and
   `Pd'.exceptional`, with `FunctionalEquationComparison.FiniteAdditiveSupport ψ S`, such
   that every finite factor choice `c` satisfies `c.IsUnramifiedOutside S`, and, for all
   archimedean components `aR`, `aC` of `ψ` and all parameter lists `dR`, `dR'`, `dRd`,
   `dRd'`, `dC`, `dC'`, `dCd`, `dCd'` of the four realizations,
   `c.CompletedEquationHolds S infiniteL dualInfiniteL infiniteEpsilon`. Here `infiniteL`
   and `dualInfiniteL` are the products of the inverse denominators of `realPairLFactor`
   and `complexPairLFactor` for the pair and for the contragredient pair, and
   `infiniteEpsilon` is the product of `realPairEpsilon` and `complexPairEpsilon` at the
   components `aR v`, `aC v` with their self-dual measure scales.

`CompletedEquationHolds` asserts that there are a real `σ` and functions `Λ`, `Λd`,
meromorphic on `ℂ`, such that for `Re s > σ` the finite Euler products of `c` and of the
contragredient pair converge absolutely, with `Λ` and `Λd` equal to the archimedean factor
times the Euler product; and that off a discrete subset of `ℂ`
`Λ(s) = (∏_(v ∈ S) ε_v(s)) · infiniteEpsilon(s) · Λd(1 - s)`.

## Proof as implemented

The proof is the single term

```lean
cuspidalPairFunctionalEquationReduction cuspidalPairLocalData
  cuspidalArchimedeanParameterExistence cuspidalPairCompletedEquation
```

`Langlands.Global.cuspidalPairFunctionalEquationReduction` (module
[`CuspidalPairFunctionalEquationReduction`](CuspidalPairFunctionalEquationReduction.md))
proves `CuspidalPairFunctionalEquationReductionStatement.{u, uQ}`, the implication

```lean
CuspidalPairLocalDataStatement.{u, uQ} →
  CuspidalArchimedeanParameterExistenceStatement.{u} →
    CuspidalPairCompletedEquationStatement.{u, uQ} →
      CuspidalPairGlobalFunctionalEquationStatement.{u, uQ}
```

The proof supplies the three premises as theorems of the Library, at the same universes:

1. **Local data.** `Langlands.Global.cuspidalPairLocalData` (module
   [`CuspidalPairLocalDataProof`](CuspidalPairLocalDataProof.md)) proves
   `CuspidalPairLocalDataStatement.{u, uQ}`. From the theorems of
   `Langlands.Global.Factors.CuspidalPairFiniteLayer` it gives a finite factor choice
   (`nonempty_finitePairFactorChoice`), the archimedean components of `ψ`
   (`exists_isRealAdditiveComponent`, `exists_isComplexAdditiveComponent`) and a finite set
   `S` of finite places containing the four exceptional sets, supporting `ψ`, and outside
   which every factor choice is unramified (`exists_isUnramifiedOutside`).
2. **Archimedean parameters.** `Langlands.Global.cuspidalArchimedeanParameterExistence`
   (module
   [`CuspidalArchimedeanParameterExistenceProof`](CuspidalArchimedeanParameterExistenceProof.md))
   proves `CuspidalArchimedeanParameterExistenceStatement.{u}`: every actual cuspidal
   realization of `GL_(r+1)` over a number field with compact adele quotient has a real
   standard-module parameter at every real place and a complex one at every complex place.
   The reduction applies it to each of `T`, `T'`, `Td` and `Td'`.
3. **Completed equation.** `Langlands.Global.cuspidalPairCompletedEquation` (module
   [`CuspidalPairCompletedEquationProof`](CuspidalPairCompletedEquationProof.md)) proves
   `CuspidalPairCompletedEquationStatement.{u, uQ}`: for every finite set of finite places
   containing the four exceptional sets and supporting `ψ`, every finite factor choice
   unramified outside it, and all archimedean components and parameter lists, the completed
   equation holds. The reduction applies it to the set `S` of step 1 and its properties.

The reduction assembles the conclusion by logic alone. The first conjunct consists of the
factor choice and the additive components of step 1 and the parameters of step 2, at each
real and each complex place. The witness of the existential is the set `S` of step 1, with
its four inclusions and `FiniteAdditiveSupport ψ S`. For each factor choice `c` the proof
gives `c.IsUnramifiedOutside S` from step 1 and the completed equation from step 3 at `S`
and `c`. The archimedean products `infiniteL`, `dualInfiniteL` and `infiniteEpsilon` are
written with the same formula in `CuspidalPairCompletedEquationStatement` and in the target,
so no rewriting is needed.

## Analytic and local inputs

The global Rankin–Selberg argument is in `cuspidalPairPartialGammaEquation`. It applies
`cuspidalPairPartialGammaGlobalReduction` to the theorems on analytic properties,
unfolding, Euler factorization, dual Euler factorization and the semi-local equation
in equal and unequal ranks. `cuspidalPairPartialGammaReduction` restores the finite
L-factors at the places of `S`. It uses
`FinitePairFactorChoice.isPadicSymmetricGammaFactor` and
`RankinSelberg.genericLanglandsPairEpsilonFactorComparison` to identify the integral
gamma factors in the partial equation with the expressions built from the finite
factor choice. See [the partial equation](CuspidalPairPartialGammaEquationProof.md) and
[its reduction to the completed equation](CuspidalPairPartialGammaReduction.md).

At infinity, `cuspidalArchimedeanParameterExistence` supplies the parameter lists. The
proof applies `realPlaceFunctionalEquation` and `complexPlaceFunctionalEquation` to
each set of supplied lists through `equalSemilocalEquation` and
`unequalSemilocalEquation`. Both semi-local arguments use `archimedeanCentralSign` in
the cancellation of the local signs. This gives the completed equation for each
eligible choice of lists, with the meromorphic functions attached to its own
archimedean products. See [the equal-rank equation](../RankinSelberg/EqualSemilocalEquationProof.md)
and [the unequal-rank equation](../RankinSelberg/UnequalSemilocalEquationProof.md).

The unramified identity `exists_isUnramifiedOutside` used in `cuspidalPairLocalData`
gives `pairEulerPolynomial` of the Satake spectra as the two L-polynomials outside
`S`, and gives `ε_v = 1` there. The Euler factorization theorems used in the partial
equation identify the factors of the two unfolded integrals at those places.
See [the local data](CuspidalPairLocalDataProof.md) and
[the partial equation](CuspidalPairPartialGammaEquationProof.md).

For general central characters, the equal-rank global analytic argument uses the
original characters `ω`, `ω'` in the integral. The convergence argument uses a
unitarizing determinant twist in `cuspidalSatakeBoundReduction` to bound the original
Satake eigenvalues. `cuspidalPairCompletedEquationReduction` uses these bounds for all
four presentations to prove absolute convergence of the two Euler products on a
common right half-plane. See [the equal-rank analytic proof](../RankinSelberg/EqualAnalyticProof.md),
[the Satake bound](CuspidalSatakeBoundReduction.md) and
[the convergence argument](CuspidalPairCompletedEquationReduction.md).

## Check

`lean_check` of this module reported 0 errors and 0 warnings. Its inspection of
`Langlands.Global.cuspidalPairGlobalFunctionalEquation` reports a theorem with the level
parameters `u`, `uQ` that depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Declarations

- `Langlands.Global.cuspidalPairGlobalFunctionalEquation :
  CuspidalPairGlobalFunctionalEquationStatement.{u, uQ}` (theorem).

## Sources

Provenance: *derived*. The proof combines the Library theorems above. The equation it
proves is the global Rankin–Selberg functional equation of the following sources; the
correspondence between the Lean statement and the sources, the normalizations and the scope
(cuspidal pairs with supplied contragredients) are in
[`CuspidalPairFunctionalEquationStatement.md`](CuspidalPairFunctionalEquationStatement.md).

- J. W. Cogdell, *Analytic theory of L-functions for GL_n* (2004),
  `cogdell-2004-analytic-theory-gln`, SHA-256
  `8117f145869274324b12344dc83fa3289e3bd27c515b8d0d4a0211cd64174944`: Theorem 4.1, printed
  p. 219 (PDF p. 222), and its proof, printed pp. 219–220 (PDF pp. 222–223), which restores
  the local factors at the places of `S` and completes the partial equation with the local
  functional equations.
- J. Getz and H. Hahn, *An Introduction to Automorphic Representations* (2024),
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`: the Euler product
  (11.23) and the ε-product (11.24), printed p. 308 (PDF p. 319), and the functional
  equation of Theorem 11.7.1, printed p. 309 (PDF p. 320).
