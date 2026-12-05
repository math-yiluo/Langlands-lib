# Carrier-universe comparison for nongeneric pair epsilon factors: proof

`Langlands.RankinSelberg.langlandsPairEpsilonUniverseComparison` proves exactly the
proposition `Langlands.RankinSelberg.LanglandsPairEpsilonUniverseComparisonStatement.{uF, uV, uW}`
of the module `Langlands/Representation/RankinSelberg/LanglandsPairEpsilonUniverseComparisonStatement`.
The theorem has no parameters and no hypotheses: every quantifier of the statement
stays inside it (the prime `p`, the p-adic field `F` with its canonical topological
data, the unitary additive character `ψ`, an arbitrary additive Haar measure `ν` on
`F`, the ranks `r + 1` and `t + 1`, the representations `π` and `σ` with carriers in
`Type (max uF uV)` and `Type (max uF uW)`, and the monomial `e = (c, m)`). The three
universes `uF`, `uV`, `uW` stay independent. The statement module and everything it
imports are unchanged.

## What is proved

The hypothesis is `IsLanglandsPairEpsilonFactor.{uF, max uF uV, max uF uW} F ψ ν π σ e`,
the epsilon relation through square-integrable Langlands data whose blocks have
carriers in the saturated universes `max uF uV` and `max uF uW`. The conclusion is
`IsLanglandsPairEpsilonFactor.{uF, uV, uW} F ψ ν π σ e`, the same relation with blocks
in `uV` and `uW`, for the same `π`, `σ` and `e`. The relation has three clauses (see
`Langlands/Representation/RankinSelberg/LanglandsFactors`): a datum presenting `π`
exists, a datum presenting `σ` exists, and for all data `d`, `d'` presenting `π` and
`σ` the monomial `e` is the product `epsilonFactorProduct b` of block epsilon factors
`b i j` with `IsPadicRankEpsilonFactor F ψ ν (d.blocks i) (d'.blocks j) (b i j)`.

## Implemented proof

The module proves two auxiliary theorems in the namespace
`Langlands.PadicField.TopologicalData.SquareIntegrableLanglandsDatum`, for a
representation `π` of `GL_n(F)` with carrier in `max uF uV` and the canonical
topological data of `F`.

- `exists_small_isLanglandsQuotient`: if some
  `D : SquareIntegrableLanglandsDatum.{max uF uV, uF}` satisfies `D.IsLanglandsQuotient π`,
  then some `d : SquareIntegrableLanglandsDatum.{uV, uF}` does. Every block `D.blocks i`
  is irreducible (`D.irreducible i`), so
  `padicIrreducibleSmoothSmallRealization.{uF, max uF uV, uV}` gives an irreducible smooth
  representation `b i` with carrier in `uV` and an equivalence `E i` from `D.blocks i`.
  The datum is `D.withBlocks b E`, with the shape of `D` and the blocks `b i`; it
  carries irreducibility, essential square-integrability and the unitary exponent
  data of the blocks along the `E i`.
  `D.withBlocksInducedEquiv b E` is an equivalence between the normalized inductions
  of the two data, and `Classification.IsIrreducibleQuotient.of_equiv` carries the
  quotient relation along it.
- `universeLift_isLanglandsQuotient`: if `d : SquareIntegrableLanglandsDatum.{uV, uF}`
  presents `π`, then so does `d.universeLift.{uF, uV, uF}`, the datum with the shape
  of `d` whose blocks are the `ULift`s `SmoothRep.universeLift (d.blocks i)` in
  `max uF uV`. The proof applies `Classification.IsIrreducibleQuotient.of_equiv` to
  `d.universeLiftInducedEquiv`.

The theorem then proves the three clauses of the conclusion.

1. The saturated datum presenting `π` given by the hypothesis yields a datum in `uV`
   presenting `π` by `exists_small_isLanglandsQuotient` at `uV`.
2. The same argument at `uW` gives a datum presenting `σ`.
3. Let `d` (blocks in `uV`) and `d'` (blocks in `uW`) present `π` and `σ`. By
   `universeLift_isLanglandsQuotient` the lifted data `d.universeLift` and
   `d'.universeLift` present `π` and `σ`, so the universal clause of the hypothesis
   gives `b` with `IsPadicRankEpsilonFactor F ψ ν` for every pair of lifted blocks and
   `e = epsilonFactorProduct b`. The lifted data have the shapes of `d` and `d'`, so
   `b` is indexed by the blocks of `d` and `d'`. For each pair `(i, j)`,
   `IsPadicRankEpsilonFactor.congr_equiv` (module `RankinSelberg/LanglandsFactorDescent`)
   applied to the equivalences `SmoothRep.universeLiftEquiv (d.blocks i)` and
   `SmoothRep.universeLiftEquiv (d'.blocks j)` turns the factor of the lifted blocks
   into the factor of `d.blocks i` and `d'.blocks j`. The same `b`, hence the same
   `e`, certifies `d` and `d'`.

This is the route described in the statement's Markdown. It uses no analytic input
and no classification, exhaustion or uniqueness theorem; `ψ` and `ν` are kept fixed,
so no self-duality of `ν` is used.

The `lean_check` inspection of the theorem reports the level parameters `uF`, `uV`,
`uW` and only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

The statement is internal to the Library and has no literature source; its
mathematical content is that the epsilon factor of a pair through Langlands data
(Henniart 2002, §2.8, printed page 596) depends only on the isomorphism classes of
the essentially square-integrable blocks, while the Lean definitions fix a carrier
universe for the blocks.
