# Langlands parameters of irreducible admissible archimedean blocks

The module proves that every irreducible admissible block of `GL_n(ℝ)` or `GL_n(ℂ)` has a
Langlands parameter in the sense of the archimedean parameter systems `realParameterSystem`
and `complexParameterSystem` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor`), and hence
that every family of irreducible admissible blocks has block parameters.

## Results

- `exists_complexLanglandsParameter`: for an irreducible admissible block `b` of `GL_n(ℂ)`
  there is a list `ds` of characters of `ℂ^×` with `IsComplexLanglandsParameter b ds`.
- `exists_realLanglandsParameter`: for an irreducible admissible block `b` of `GL_n(ℝ)`
  there is a list `ds` of real blocks with `IsRealLanglandsParameter b ds`, that is, of total
  rank `n`, in Langlands order, with every induced block of positive weight, and with a
  nonzero standard intertwiner from the standard module of `ds` to `b`.
- `exists_realBlockParameters` and `exists_complexBlockParameters`: for blocks `π_i` that
  are all irreducible admissible there are lists `ds` with `IsBlockParameters S π ds`, for
  `S = realParameterSystem` and `S = complexParameterSystem`.

## Proof

For `ℂ` the parameter relation `IsComplexLanglandsParameter` is the conclusion of the
Langlands classification `complexLanglandsQuotient`, applied to the `K`-finite
`(𝔤, K)`-module of the block; it is a `(𝔤, K)`-module of the required kind by
`isComplexGKModule_kFinite`.

For `ℝ` the Langlands classification `realLanglandsQuotient` gives real blocks `ds` of total
rank `n` in Langlands order with a nonzero standard intertwiner `realStandardModule n ds → b`.
The relation `IsRealLanglandsParameter` also asks every induced block to have positive
weight. The list is changed by `RealWeightNormalization.normalizeBlocks`: an induced block
of the character `(z / |z|)^m |z|^{2t}` with `m < 0` is replaced by its conjugate, of weight
`-m`, and one with `m = 0` by the two characters `sgn(x) |x|^t` and `|x|^t` of `ℝ^×`. This is
the identification of Weil-group representations recalled in the Markdown of
`NormalizingFactor` (Knapp 1994, (3.1)–(3.3)). The module checks that the change keeps
what the relation needs:

- the total rank (`realRank_normalizeBlocks`);
- the Langlands order (`isRealLanglandsOrdered_normalizeBlocks`), since every new block has
  the exponent of a block of the original list (`exists_exponent_of_mem_normalizeBlocks`);
- the standard module itself (`realStandardModule_normalizeBlocks`). The Library defines
  `realStandardModule n ds` by the character `realPositionCharacter ds` of the diagonal
  torus and by a condition on Fourier coefficients in the angles of the induced blocks,
  which involves only the absolute values of their weights. Both are unchanged
  (`realPositionCharacter_normalizeBlocks`, `blockWeight_normalizeBlocks`,
  `fourier_condition_iff`): an induced block of weight `0` and the two characters
  `sgn(x) |x|^t`, `|x|^t` give the same characters of the torus at their two positions, its
  Fourier condition, for absolute weight `0`, is vacuous, and conjugation does not change the
  absolute value of the weight.

Every induced block of the new list has positive weight
(`weight_pos_of_mem_normalizeBlocks`), so the original intertwiner witnesses
`IsRealLanglandsParameter b (normalizeBlocks ds)`.

The block-family statements choose a parameter for each block.

## Sources

- A. W. Knapp, *Local Langlands correspondence: the archimedean case*, in *Motives*, Proc.
  Sympos. Pure Math. 55, Part 2 (1994), 393–410: the Langlands classification (Theorem 1,
  printed p. 400) and the irreducible representations of the Weil group of `ℝ`
  ((3.1)–(3.3), pp. 401–402).

The classification itself is used through the Library's theorems `realLanglandsQuotient` and
`complexLanglandsQuotient`.
