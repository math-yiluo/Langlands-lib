# Comparing extensions of an irreducible representation

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open
subgroups*, Annals of Mathematics Studies 129 (1993), (5.2.2)(ii) and its proof,
printed pp. 166, 175 (PDF pp. 178, 187). The dimension input in the application
is (5.1.8), printed p. 160 (PDF p. 172). The retained source
`bushnell-kutzko-1993-admissible-dual-gln` has SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.

`exists_character_twist_of_equiv_restriction` compares two representations
of a group on separate complex carriers. They restrict to equivalent
representations on a normal subgroup, with finite dimension and
irreducibility on the first carrier. An equivalence of the restrictions
identifies their intertwining space with the endomorphism space of the
irreducible restriction. Schur's lemma gives dimension one. Conjugation by
the original group acts on this line, so the restricted equivalence is an
eigenvector for a complex character. The normal subgroup fixes the line.
The eigenvector relation makes the underlying restricted equivalence an
equivalence from the scalar twist to the second representation.

`tprodCharacterEquivTwist` identifies the tensor with the character line
with scalar twisting, using the tensor right unitor. Representation
equivalences transport each intertwining space by composing the linear
operator with the equivalence and its inverse on the two restrictions.

`intertwines_twist_of_character` retains a nonzero intertwiner when the
character agrees with its conjugate. For the converse,
`character_of_intertwines_twist` restricts both intertwining maps to the
smaller intersection, on which the character is trivial on both sides.
The one-dimensionality hypothesis makes these maps proportional there,
hence proportional as linear maps on their common carrier. Evaluating the
two larger-intersection equations on a vector with nonzero image cancels
the scalar twist and proves character agreement on that intersection.
