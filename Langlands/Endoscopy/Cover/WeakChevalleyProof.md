# Signed matrix points from a refining Chevalley system

`Langlands.Endoscopy.Cover.weakChevalley` proves `WeakChevalleyStatement`.

The two matrix conditions propagate through a word in the simple Tits
elements. In `IsWeakChevalley.conj_word`, the induction step conjugates
the signed equality for the tail and uses transitivity of agreement up to
inversion. `DualTits.isDualTitsElement_iff` supplies a word for each Tits
lift, giving `IsWeakChevalley.conj_tits`.

For any root index, `SplitExistence.exists_weylWord_root` supplies a word
carrying a simple root to the given root. Induction on this word identifies
the permutation of indices with its action on roots by injectivity of the
root map. Two signed systems agree up to inversion on the simple index, so
transport by the same Tits lift gives their agreement up to inversion on the
given index (`IsWeakChevalley.unique_sign`).

For existence, take `SplitPinning.exists_chevalleySystem` with the
normalized simple root parametrizations. `PinnedDualGroup.rootEmbedding_one`
identifies the prescribed simple matrices with the matrices of these unit
points. The `SimpleLifts` uniqueness clause identifies each simple Tits
matrix with the matrix of the pinned normalizer point, by
`PinnedDualGroup.isDualSimpleTitsElement_titsPoint`. Apply the matrix
homomorphism to the signed conjugation relation
`IsChevalleySystem.conj_titsNormalizerPoint`. The root datum equivalence
intertwines the two reflections, as follows by applying the weight
equivalence to the reflected root. Thus the target index is exactly the
one required by `IsWeakChevalley`.
