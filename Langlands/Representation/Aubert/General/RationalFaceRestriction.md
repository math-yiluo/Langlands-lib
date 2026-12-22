# The associated face on rational points

For a set $K$ of simple roots let $w$ be its longest representative as in `longestRep` for the canonical relative Coxeter system. Write $L$ for `associatedSubset`, so that conjugation by $w$ identifies the labels in $L$ with those in $K$. The embedding `associatedFaceEmbedding` sends intrinsic simple roots of the Levi scheme to $K$ by `faceLeviRootEquiv` and then to $L$ by the inverse of this label identification. The corresponding face removes all roots outside $L$ and the images of the removed inner roots.

For any point-normalizer lift $n$ of $w$, `associatedFace_empty` identifies the parabolic and radical at the bottom of this face, after conjugation by $n$, with the opposite groups for $K$. This follows from `associatedOpposite_mem_of_pointRootSigns`, since the retained subset at the bottom is $L$.

For an arbitrary removed set $s$, `associatedFace_mem` identifies membership in the inner parabolic and radical with membership of the Levi point conjugated by $n^{-1}$ in the corresponding ambient face groups. The retained roots are the image of the complement of $s$. Mapping their labels back from $L$ to $K$ cancels the inverse label identification. Thus `associatedRestrictedParabolic_unipotent_mem` combines with `faceLevi_mem` to give the two equivalences.

These subgroup tests relate the normalized Aubert terms for a Levi and for the ambient group in the setting of AGIKMS, Appendix B.1–B.2, Theorem B.2.3(5).
