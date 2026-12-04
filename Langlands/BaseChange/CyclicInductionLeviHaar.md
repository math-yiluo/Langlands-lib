# Common centralizer measures for cyclic induction descent

`CyclicInductionLeviHaarAt F E b hG hH hn hBlocks L` compares two ways of
transporting a product of block centralizer measures into the ambient
group `GL_{rG+1}(F)`.

`F` and `E` are `p`-adic fields in independent universes. `E` is a
finite extension of `F`, compatible with the `ℚ_p`-structures, and `b`
is an `F`-basis of `E` indexed by `Fin d`. The standard two-block shapes
`succBlockShape mH hH` of `GL_{rH+1}(E)` and `succBlockShape mG hG` of
`GL_{rG+1}(F)` satisfy `rG + 1 = (rH + 1) d` and
`mG i + 1 = (mH i + 1) d` for both blocks. For a Levi element `L` of
the smaller shape, `LG = restrictionLeviComponents b hG hH hBlocks L`
restricts each block to `F` by `b` and reindexes it. Let `γ` be the
Levi embedding of `L` in `GL_{rH+1}(E)`.

Assume that the restriction of each block `L i` is regular semisimple.
Assume also that the characteristic polynomials of the two blocks are
coprime, both for `L` and for `LG`. Let `μ i` be σ-finite measures on
the centralizers of the blocks `L i`. Let `μG i` be the pushforward of
`μ i` to the centralizer of the restricted block `LG i` under
`restrictionCentralizerAtRankContinuousMulEquiv`. The statement equates
two measures on `GL_{rG+1}(F)`.

- The first is the product measure `finTwoSubgroupMeasure` of the
  `μ i`. It is carried to the centralizer of `γ` by
  `ordinaryLeviCentralizerEquiv` and then pushed into `GL_{rG+1}(F)` by
  the restriction embedding `restrictionEmbeddingAtRank b hn`.
- The second is the product measure of the `μG i`. It is carried to the
  centralizer of the Levi embedding of `LG` by
  `ordinaryLeviCentralizerEquiv` and then pushed forward by the
  inclusion of that centralizer.

The theorem `cyclicInductionLeviHaar` proves the statement for every
`L`.

## Proof

The blockwise centralizer isomorphisms
`restrictionCentralizerAtRankContinuousMulEquiv` assemble into a
continuous isomorphism `e` between the product subgroups of block
centralizers. `map_finTwoSubgroupMeasure` shows that `e` carries the
product of the `μ i` to the product of the `μG i`.

It remains to identify the two maps from the product of the smaller
block centralizers into `GL_{rG+1}(F)`. One embeds a pair of block
centralizer elements by the `E`-Levi embedding and then restricts it to
`F`. The other first applies `e` and then the `F`-Levi embedding.
`restrictionEmbedding_leviEmbedding` shows that restricting a two-block
Levi element equals, after reindexing, the Levi embedding of its
restricted blocks, so these maps agree. Composition of pushforwards
along the measurable maps then gives the equality.

## Source

The statement is derived for the measure bookkeeping in the two-block
parabolic descent of Waldspurger, *Sur les intégrales orbitales tordues
pour les groupes linéaires : un lemme fondamental*, Canad. J. Math. 43
(1991), VIII.5, pp. 894–895. Henniart–Herb, *Automorphic induction for
GL(n) (over local nonarchimedean fields)*, Duke Math. J. 78 (1995),
3.5–3.6, pp. 140–141, use one measure on the common centralizer
`G_γ = H_γ` in both orbital integrals of the matching identity.
