# Integral cocharacters defining the real Levi faces

The Levi splitting of C. Halleck-Dubé, *The weighted fundamental lemma for
non-split groups*, arXiv:2611.26750v1, §§16–17, involves rational parabolics.
This module connects the real face indexing of `FixedLeviRow` to the signs
of invariant integral cocharacters. It concerns the root datum and leaves
the identification with subgroup schemes separate.

`Direction` records a fixed integral cocharacter as a functional on the
character lattice. Its point in the fixed space evaluates to the same
integer on each character. Conversely, `exists_direction` realizes the
positive and zero roots of a given fixed real point. Restrict evaluation
to the character lattice and take its image, a finite free abelian group
inside the reals. Its inclusion into the reals defines an element of the
real scalar extension of its dual. Apply
`RootFaceCone.exists_int_sign_realization` to the evaluations on the images
of the roots and their negatives, then compose the resulting integral
functional with the original map to the image. Invariance follows because
the map to the image was invariant. This argument works for any acting group.

`faces_iff` represents the faces by directions annihilating the bottom roots.
`restrictedRoot_zero` tests vanishing on the bottom flat using one direction
cutting out that flat exactly. Thus `parabolics_iff` identifies chambers with
positive sets of directions whose zero roots within the ambient Levi are
precisely the bottom roots. Under the root set hypothesis, `Direction.faceSpace_eq`
computes the face space by intersecting the ambient roots with the zero roots
of the direction and taking the corresponding fixed flat.
