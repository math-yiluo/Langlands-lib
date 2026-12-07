# One-block Langlands data and the factors of square-integrable pairs

Let `F` be a `p`-adic field with topological data `T`. An irreducible essentially
square-integrable representation `δ` of `GL_m(F)`, `m > 0`, is its own Langlands
quotient: the standard module of the datum with the single block `δ` is `δ`
itself. The module builds this one-block datum, shows that every datum presenting
`δ` has exactly one block, and deduces that for a pair `(δ, δ')` of such
representations the epsilon factor and the L-polynomial defined through Langlands
data (`IsLanglandsPairEpsilonFactor`, `IsLanglandsPairLPolynomial`) are the
Jacquet–Piatetski-Shapiro–Shalika factors of the pair (`IsPadicRankEpsilonFactor`,
`IsPadicRankLPolynomial`).

## Declarations

- `oneBlockDatum hm δ hirr hesi`: the square-integrable Langlands datum
  (`SquareIntegrableLanglandsDatum`) whose shape is the one-block shape
  `CuspidalSupport.LeviAdmissibility.oneBlock m hm` and whose only block is `δ`;
  its unitary exponent data are chosen by the Library theorem
  `PadicField.TopologicalData.nonempty_unitaryExponentData`.
- `reindexRflEquiv ρ`: `ρ` composed with the reindexing of `GL_m` along `rfl` is
  equivalent to `ρ`.
- `oneBlockDatumInducedEquiv`: the standard module of `oneBlockDatum hm δ _ _` is
  equivalent to `δ`.
- `oneBlockDatum_isLanglandsQuotient`: every representation `π` equivalent to `δ`
  is a Langlands quotient of `oneBlockDatum hm δ _ _`.
- `exists_isLanglandsQuotient_of_squareIntegrable`: an irreducible essentially
  square-integrable representation `δ` with carrier in the universe `max uF uV` is
  a Langlands quotient of a datum whose blocks have carriers in the universe `uV`.
- `nonempty_equiv_of_rankIso`: if `ρ` is equivalent to `A` and `A` is
  rank-isomorphic to `B` (`Classification.RankIso`), then `ρ`, reindexed along a
  given equality of ranks, is equivalent to `B`.
- `exists_singleBlock_of_isLanglandsQuotient`: if a square-integrable datum `d` of
  total rank `r + 1` presents an irreducible essentially square-integrable `δ`,
  then `d` has exactly one block, and that block (as
  `d.singleBlockRepresentation`) is equivalent to `δ`.
- `isPadicRankLPolynomial_reindex_iff`: the rank L-polynomial relation is
  invariant under reindexing both representations along equalities of ranks
  followed by equivalences.
- `isLanglandsPairEpsilonFactor_of_squareIntegrable`: for irreducible essentially
  square-integrable `δ` of `GL_{r+1}(F)` and `δ'` of `GL_{t+1}(F)`, a JPSS epsilon
  factor `e` of `(δ, δ')` is the epsilon factor of the pair through Langlands data.
- `exists_isLanglandsPairLPolynomial_of_squareIntegrable`: for `δ`, `δ'` as above
  and a self-dual Haar measure `ν` for `ψ`, there is a polynomial `P` that is both
  the L-polynomial of `(δ, δ')` through Langlands data and the JPSS L-polynomial of
  `(δ, δ')`.

## Proofs

- `oneBlockDatumInducedEquiv`: `singleBlockNormalizedProductEquiv` identifies the
  normalized induction from the one-block shape with the reindexed block, and
  `reindexRflEquiv` removes the reindexing.
- `oneBlockDatum_isLanglandsQuotient`: the composite of `oneBlockDatumInducedEquiv`
  with the equivalence `δ ≃ π` is a surjective intertwining map onto the
  irreducible `π`.
- `exists_isLanglandsQuotient_of_squareIntegrable`:
  `padicIrreducibleSmoothSmallRealization` gives an equivalent irreducible
  representation `σ` with carrier in `uV`; `σ` is essentially square-integrable,
  and `oneBlockDatum` of `σ` presents `δ`.
- `exists_singleBlock_of_isLanglandsQuotient`: the universe lift of `d`
  (`universeLift`) presents `δ`, and so does the one-block datum of `δ`. The
  uniqueness part of the Langlands classification,
  `squareIntegrableLanglandsClassification`, applied to the identity of `δ`, gives
  a bijection between the blocks of the two data with rank-isomorphic blocks. So
  `d` has one block, and `nonempty_equiv_of_rankIso` gives the equivalence.
- `isLanglandsPairEpsilonFactor_of_squareIntegrable`: both quotients have data by
  `exists_isLanglandsQuotient_of_squareIntegrable`. For any data `d`, `d'`
  presenting `δ` and `δ'`, both have one block equivalent to `δ` and `δ'`
  respectively (`exists_singleBlock_of_isLanglandsQuotient`). The constant block
  family `e` is then a family of block epsilon factors
  (`isPadicRankEpsilonFactor_reindex_iff`), and its product over the single pair
  of blocks is `e` (`Fintype.prod_eq_single`, `Fintype.sum_eq_single`).
- `exists_isLanglandsPairLPolynomial_of_squareIntegrable`: choose data `d`, `d'`
  presenting `δ` and `δ'`. `squareIntegrableDataLFactor` (Theorem (9.5) of
  Jacquet, Piatetski-Shapiro and Shalika, *Rankin–Selberg convolutions*, Amer. J.
  Math. 105 (1983)) gives the L-polynomial `P` of `(δ, δ')` as the product of the
  block L-polynomials `Q i j`. Both data have one block, so `P` is the single
  factor `Q i j`, which is the JPSS L-polynomial of `(δ, δ')` by
  `isPadicRankLPolynomial_reindex_iff`.
