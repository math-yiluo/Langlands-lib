# Assembly lemmas for the Speh-block splittings

This module collects the transport lemmas used by the proofs of the two splitting statements
of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.6.3,
printed p. 623: `spehBlockLeftSplit` (module `SpehBlockLeftSplitProof`) and
`spehBlockRightSplit` (module `SpehBlockRightSplitProof`). They move pairs of blocks and
pair-factor splittings across equalities of ranks such as
`(k₁ + k₂ + 2) n = (k₁ + 1) n + (k₂ + 1) n`, which hold only propositionally.

- `pairBlocks hm hn V W` is the block family `(V, W)` on `twoBlocks m n`; `eq_pairBlocks`
  shows that every block family on that shape is the pair of its two blocks.
- `twoBlocks_heq` and `pairBlocks_heq`: two-block shapes, and pairs of blocks, with equal
  sizes and heterogeneously equal blocks are heterogeneously equal.
- `isIrreducible_isAdmissible_of_heq`: irreducibility and admissibility pass along a
  heterogeneous equality.
- `IsPairFactorSplitting.congr_left` and `IsPairFactorSplitting.congr_contragredient`:
  `IsPairFactorSplitting` is unchanged when its first representation, or the representation
  whose contragredient is its second, is replaced by a heterogeneously equal one.
- `isIrreducible_isAdmissible_of_isSpehBlock`: a Speh block is irreducible, because it is a
  Speh quotient (`isSpeh_of_isSpehBlock`, module `SpehBlockSplitFactors`), and admissible
  (`CuspidalSupport.cuspidalEmbedding`).
