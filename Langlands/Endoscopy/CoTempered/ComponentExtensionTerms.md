# The character terms of a reindexed extension system

`ComponentEuler.extensionData` uses a bijection from a small finite index
type to the simple-root indices of an index-two terminal family `C`. It
pulls back the parabolics, Levi subgroups and radicals, and conjugates the
permutation of roots. The two center ranks of `Z` give the ordinary and
fixed shifts in `LocalGroup.ExtensionData`.

This is an internal comparison for the component character argument in
AGIKMS, §4.2 and Appendix B, especially §§B.4–B.5. It allows the indices
in the local packet models of `Classification.LocalIndexTwoAubert` to
differ from those of the terminal family, even in universe level or order.

For an involution on a stable face, twice `orbitCount` is the face
cardinality plus the number of fixed points. Indeed the subsets defined by
$x\le a(x)$ and $a(x)\le x$ are interchanged by $a$, cover the face and
meet at its fixed points. Thus `orbitCount_map` holds for any equivariant
embedding, since both cardinalities are preserved.

Given an `ExtensionSystem` for this pullback and `ExactTerminal` in the
original indexing at a label, `extension_inner` and `extension_stable`
identify its two sums with `InnerTerms` and `StableTerms` for the induced
Haar measure. On all faces the bijection preserves cardinalities. On stable
faces `map_action` identifies the stability predicates and `orbitCount_map`
preserves the fixed rank contribution. After unfolding `naturalTrace` on
a stable face the two transports agree by definition, since the group
automorphism, subgroups and action of the outside element are unchanged.

`extension_label` uses `ExtensionSystem.computes` and equality of its
support degree with the given terminal degree to deduce `LabelTerms`.
The existence of the extension system, the specified exactness and this
degree equality are hypotheses.
