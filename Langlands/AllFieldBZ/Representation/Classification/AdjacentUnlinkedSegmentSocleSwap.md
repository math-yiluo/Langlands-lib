# Swapping adjacent unlinked segment socles

For a length-two segment-socle datum of positive total rank,
`sameFactors_swap_two` compares the actual normalized products of its two
orders. The adjacent transposition equals block reversal by
`Langlands.Classification.adjacentSwap_zero_eq_revPerm`. Each supplied socle
block is irreducible, so
`Langlands.Aubert.LocalFieldGraded.sameFactors_reverseProduct` gives equality of
Jordan–Hölder factors with multiplicities. This comparison applies to both
linked and unlinked pairs.

For unlinked segments, `twoSegmentSocleCommutation` applies the supplied
`UnlinkedSegmentSocleProductIrreducibleStatement` to both orders. The total
rank is positive because it sums two positive segment degrees.
`Langlands.nonempty_equiv_of_isIrreducible_of_sameFactors` identifies the
irreducible products using their one-factor composition series.
`adjacentUnlinkedSegmentSocleSwap` applies this result to the merged two-block
datum and lifts the isomorphism through `AdjacentSegmentSwapLifting.lift`.

These are the constituent comparison of Zelevinsky's Theorem 1.9, printed
p. 174, and the argument of Proposition 6.4(1), printed p. 189, using the
sufficient direction of Theorem 4.2, printed p. 184. Literature ID
`zelevinsky-1980-induced-ii`, SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
[Zelevinsky (1980)](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)
