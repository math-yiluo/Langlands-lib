# Lifting an adjacent swap through an ordered product

`AdjacentSegmentSwapLifting` regroups an ordered segment product over the block
shape obtained by merging two neighboring slots. The inner data retain the
specified segments and their actual smooth blocks. The two refinements agree
outside the merged slot. At that slot `swappedFiber_eq_permute` identifies the
swapped datum with the two-entry permutation of `mergedFiber`.

The theorem `lift` takes an isomorphism of the two inner products at the merged
slot. It uses this isomorphism there and the identity elsewhere. The normalized
product functor maps that family of isomorphisms to an isomorphism between the
regrouped products. The two applications of
`Langlands.AllFieldBZ.Parabolic.orderedProductRegrouping` identify the regrouped
products with the original orders. The construction also restricts supplied
segment-socle witnesses to the direct inner data.

This is the induction-in-stages argument used for adjacent transpositions in
Zelevinsky's Proposition 6.4(1), printed p. 189, via the associativity of
normalized products in §1.7, printed p. 173. Literature ID
`zelevinsky-1980-induced-ii`, SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
[Zelevinsky (1980)](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)
