# Changing coordinates on a disc modification

The homomorphism from local Picard groups in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §4.15, p. 84,
uses modifications of the trivial torsor. The following auxiliary
equivalence allows the disc used for patching and the disc used to
evaluate a Grassmannian to have different presentations.

Work over a scheme $S$ with a flat locally finitely presented group
scheme $G$. Consider maps $U\leftarrow K\to D$ over $S$, a $G_U$-torsor
$I$, and a section of $I$ over $K$. A modification consists of a
$G_D$-torsor $P$ with an equivariant isomorphism $I_K\to P_K$.
`transitionEquivalence` identifies this category with the category of
$G_D$-torsors with a section over $K$. It evaluates the transition on
the chosen section. The inverse on objects exists by `transitionEquiv`,
which also recovers the commutative triangle for a morphism from
preservation of the section.

Suppose there are isomorphisms $D'\to D$ and $K'\to K$ over $S$
intertwining the maps from the punctures to the discs.
`changeDisc` transports the framed torsors by restriction. Restriction
along the inverse square is an inverse up to isomorphism by the
composition and identity isomorphisms for framed restriction.
`discRestrictionObj` restricts a global torsor with a section over $K$
to the framed torsor on $D$. The map `changeDiscMap` compares the two
restrictions by projecting both sections to the original torsor.

Take $D'=\operatorname{Spec} A[[z]]$ and
$K'=\operatorname{Spec} A((z))$ for an algebra $A$ over a commutative
ring $k$, with the usual puncture map. Choose an affine group scheme
$H$ over $\operatorname{Spec} k[[z]]$ and an isomorphism from $G_{D'}$
to its extension to $D'$. `punctureClasses` gives the discrete category
of points of the torsor Grassmannian of $H$ at $A$. Changing the group
back gives surjectivity, `framed_eq_iff` identifies equality of classes
with existence of an arrow, and `framed_unique` gives uniqueness.
`modificationClasses` composes the three equivalences.

For a global reference torsor with a section over $U$, use the induced
section over $K$. For a second global torsor with section $w$ over $U$,
`modificationClasses_direct` computes the class of the corresponding
transition. It is the direct restriction of the second torsor to $D'$
with the section pulled back along $K'\to K\to U$. The proof uses
`openFrameEquiv_point` followed by `changeDiscMap`. This computation
assumes the coordinate isomorphisms and the comparison of groups.
