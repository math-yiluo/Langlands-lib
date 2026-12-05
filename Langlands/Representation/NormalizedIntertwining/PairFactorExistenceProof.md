# Existence of the Rankin–Selberg factors of the normalizing factor: proof

`Langlands.NormalizedIntertwining.inversionPairFactorsExistence` proves exactly the
proposition `Langlands.NormalizedIntertwining.InversionPairFactorsExistence.{uF, uV}` of
the module `Langlands/Representation/NormalizedIntertwining/PairFactorExistence`. The
theorem has no parameters and no hypotheses beyond those of the statement: the prime
`p`, the p-adic field `F` with its canonical topological data, the unitary additive
character `ψ`, the self-dual Haar measure `ν : SelfDualHaar F.canonicalTopologicalData ψ`,
the block shape `B` of `N`, the blocks `π_i` with carriers in `Type (max uF uV)`, their
irreducibility and admissibility, and the permutation `σ ∈ S_m` all stay quantified in
it. The statement module and everything it imports are unchanged.

## What is constructed

The proof produces functions `L : Fin m → Fin m → ℂ[X]` and
`e : Fin m → Fin m → ℂˣ × ℤ` with `IsInversionPairFactors F ψ ν σ π L e`: for every
pair `(i, j) ∈ inv(σ)` (`permutationInversions`),

- `IsBlockPairLPolynomial F ψ ν (π i) (contragredientBlock π j) (L i j)`, that is,
  `L(s, π_i × π̃_j) = 1 / (L i j)(q^{-s})` as the Library's
  `RankinSelberg.IsLanglandsPairLPolynomial.{uF, uV, uV}` through Langlands data;
- `IsBlockPairEpsilonFactor F ψ ν (π i) (contragredientBlock π j) (e i j)`, that is,
  `ε(s, π_i × π̃_j, ψ) = c q^{-ms}` for `e i j = (c, m)` as the Library's
  `RankinSelberg.IsLanglandsPairEpsilonFactor.{uF, uV, uV}`.

`L i j` and `e i j` are chosen, by `choose`, for every pair of block indices, not only
for the inversions; only the inversions are constrained by the statement. By the
Library's `IsLanglandsPairLPolynomial.unique` and `IsLanglandsPairEpsilonFactor.unique`
the values at the inversions are the factors themselves.

## Implemented proof

The module proves two auxiliary theorems and the main theorem.

1. `exists_blockPairFactors F ψ ν hn ht π π' hπ hπ'`: for `0 < n`, `0 < t` and
   irreducible admissible `π` of `GL_n(F)` and `π'` of `GL_t(F)`, both with carriers in
   `max uF uV`, there are `P` and `e` with
   `IsBlockPairLPolynomial.{uF, uV} F ψ ν π π' P` and
   `IsBlockPairEpsilonFactor.{uF, uV} F ψ ν π π' e`. Writing `n = r + 1` and
   `t = s + 1` reduces the two block relations to their positive-rank cases.
   - The L-polynomial is given by
     `RankinSelberg.langlandsPairLFactorExistence.{uF, uV, uV}` (module
     `RankinSelberg/LanglandsPairLFactorExistenceProof`), which proves
     `LanglandsPairLFactorExistenceStatement` and returns
     `IsLanglandsPairLPolynomial.{uF, uV, uV} F ψ ν.val π π' P` directly.
   - `RankinSelberg.langlandsPairEpsilonFactorExistence.{uF, uV, uV}` (module
     `RankinSelberg/LanglandsPairEpsilonFactorExistenceProof`) proves
     `LanglandsPairEpsilonFactorExistenceStatement` and returns `e` with
     `IsLanglandsPairEpsilonFactor.{uF, max uF uV, max uF uV} F ψ ν.val π π' e`: the
     square-integrable data in this relation have blocks in the saturated universe
     `max uF uV`. The block relation of the target uses data with blocks in `uV`.
     `RankinSelberg.langlandsPairEpsilonUniverseComparison.{uF, uV, uV}` (module
     `RankinSelberg/LanglandsPairEpsilonUniverseComparisonProof`), applied at `ν.val`,
     turns the saturated relation into
     `IsLanglandsPairEpsilonFactor.{uF, uV, uV} F ψ ν.val π π' e` with the same `e`.
2. `contragredientBlock_isIrreducible_isAdmissible F π j hπ`: if the block `π_j` is
   irreducible and admissible, so is its smooth contragredient
   `contragredientBlock π j`. Compact open subgroups of `GL_{N_j}(F)` are cofinal among
   its open subgroups (`GeneralLinear.compactOpen_cofinal`). Under this hypothesis
   `SmoothRep.isAdmissible_contragredient_iff` gives admissibility of the
   contragredient, and `SmoothRep.isIrreducible_contragredient_iff`, which needs the
   admissibility of `π_j`, gives its irreducibility (both in the module
   `Category/Contragredient`). The topological group structure is
   `generalLinearTopologicalGroup (B.size j)`, the one used by `contragredientBlock`.
3. `inversionPairFactorsExistence`: for every pair of block indices `(i, j)` the block
   sizes are positive (`B.positive`), `π_i` is irreducible and admissible by
   hypothesis and `π̃_j` by item 2, so item 1 gives `P` and `e` for the pair
   `(π_i, π̃_j)`. Choosing them for all `(i, j)` defines `L` and `e`, and the
   relations hold in particular on `inv(σ)`.

The `lean_check` inspection of the theorem reports the level parameters `uF`, `uV`
and only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

The statement follows Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
ÉNS (4) 22 (1989), §I.1, printed p. 607, and §I.2 (5), printed p. 609 (see the paired
Markdown of `PairFactorExistence`). The two existence results the proof uses carry
their own sources: the L-factor through the Langlands classification is Jacquet,
Piatetski-Shapiro and Shalika, *Rankin–Selberg convolutions*, Amer. J. Math. 105
(1983), (9.4), printed p. 458, and the ε-factor through square-integrable data is
Henniart, *Une caractérisation de la correspondance de Langlands locale pour GL(n)*,
Bull. Soc. Math. France 130 (2002), §2.8, printed p. 596. The proof follows these
sources in defining the factors of `π_i × π̃_j` through Langlands data; the carrier
universe comparison and the use of contragredients are its only additional steps.
