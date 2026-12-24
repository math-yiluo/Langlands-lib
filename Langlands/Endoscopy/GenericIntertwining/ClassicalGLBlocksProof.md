# From parameter matrices to the split central action

`classicalGLBlocks` proves `ClassicalGLBlocksStatement`. First,
`GLBlocks.Coordinates.det` computes the determinant by induction on the
coordinate construction. The triangular case uses the product of the
diagonal entries. Conjugation cancels in the determinant, and the
multiplication and inversion rules follow from the two homomorphisms.

`GLBlocks.reciprocity_neg_one` compares two isomorphisms of the Weil
abelianization with $F^\times$. Their composite, using the inverse of
the first, is an automorphism of $F^\times$. The image of $-1$ squares
to one. If the image is one, injectivity gives $-1=1$, so in either case
the automorphism fixes $-1$.

Apply `GLNormalization.artin_correspondence` to the supplied full map.
By the preceding observation the Artin reciprocity candidate sends the
same $w$ to $-1$. Its determinant compatibility gives the central action
on the class. `localWDClass_determinant` and `determinantLClass_apply`
identify the scalar with $\det\phi(w,1)$. The lemma
`AssemblyDeterminant.centralActsBy_apply` transfers this action to the
actual representative $A$.

Move the scalar through the intertwiner. For the opposite orientation,
apply the action of $-I_s$ twice on $A$. Its square is the identity, so
multiplication by the inverse scalar gives the same result on every
image vector. Thus all generators belong to the kernel of
$\pi(m)-\tau(y)\mathrm{id}$. Their span is the whole space. Finally
`classicalCentralBlocks` extends the conclusion from these signed blocks
to all split central cocharacters.
