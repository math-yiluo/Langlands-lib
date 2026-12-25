# Computing the two orbital products

`blockEvaluation` proves `BlockEvaluationStatement`. Fix a block
realization `B`, indices `R` and a finite set `S` of finite places with
`R.Evaluates S`.

**Unit rows.** Let \(p \notin S\). Since `B.bound ⊆ S`, the field
`B.exceptional` puts the exceptional set `B.E` inside `transferBlocks S`,
so the block `some p` is not exceptional. The unit matching field `unit`
of `MatchingFamily.Inputs`, read at the chosen point `R.atBlock j (some p)`,
then gives `sourceUnit p j = stableUnit p j` for every global row `j`
(private lemma `units`).

**Convergence.** The field `normalized` says that for each row `j` the set
of finite places where the stable unit value differs from one is finite.
Its preimage in the complement of `S` is finite, so the product of the
stable unit values over that complement has finite multiplicative support
and converges to its `tprod` (private lemma `outside`). By the unit rows
the source unit product is the same function, so it has the same limit.

**Source formula.** For a source Hecke test with factors `w` at the joint
infinite block and `t` at the finite places, `B.source.factors w t` gives
local source tests on every block. The field `existsMatches` of
`MatchingFamily.Inputs` chooses for each block a stable local test `y i`
matching it. Their pure tensor over `transferBlocks S` matches the source
tensor (`MatchingFamily.matchesAt_tprod`), and after inclusion into the
restricted products at the exceptional set the two still match
(`MatchingFamily.matches_includeAt`). By `MatchingFamily.Inputs.matches_iff`
the transfer of the source class equals the class of the included stable
tensor. Rewriting the transfer with `B.source_eq` and evaluating this class
by the field `formula` of `Evaluates` gives the weight, the stable orbital
value of the tensor at the chosen indices, and the outside product.
`OrbitalFamily.orbitalAt_tprod` writes that value as the product of the
local stable values, and local matching replaces each by the source row.
The private lemma `prod_blocks` separates the factor at the joint infinite
block `none` and reindexes the others by the injective map `some` over `S`;
the result is the joint transfer row times the product of the place
transfer rows of `R.productRows`.

**Target formula.** For a target test, `B.target_eq` writes its image as
the evaluation of the class of `B.target.tensor`, which unfolds
(`HeckeData.BlockMaps.tensor`) to an included pure tensor. The field
`formula`, `OrbitalFamily.orbitalAt_tprod` and `prod_blocks` give the
joint stable row times the product of the place stable rows, together with
the convergent outside product from `outside`.

These two formulas form `ProductRows.Factors B.M B.N S` (private lemma
`factors`); with the unit rows this is the first conjunct of the statement.

**Localization.** For product data `P` with `P.BlockRows` and an active
datum `d`, `BlockRows` supplies a realization `B` and indices `R` whose
levels agree with those of `P`, whose rows refine those of `P`, and which
evaluate at `finitePlacesIn S`. The first part then gives the factor
formulas and unit rows, and these with the levels `B.M`, `B.N`, the rows
`R.productRows` and the refinement are the data that
`ProductData.RestrictedFormulas` asks for at `d`.
