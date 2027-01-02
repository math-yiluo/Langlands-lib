# The pinned action on a dual Levi

`Langlands.Endoscopy.MW.dualFaceAction` proves `DualFaceActionStatement`.

First consider an arbitrary cocharacter $i$ of an affine complex group
with a closed matrix representation. A point centralizing $i$ commutes
with its values on all complex points. Conversely, commutation of the
matrices gives equality of the conjugated cocharacter and $i$ on complex
points by faithfulness. The source $\mathbb G_m$ is smooth and reduced,
so these morphisms agree. Identifying the torus centralizer with the
dynamic centralizer now gives the asserted equality of matrix subgroups.
This argument allows a kernel for $i$.

The pinning square reduces preservation of the cocharacter to an equality
of torus morphisms. Pair against every character and use inverse transpose
duality to deduce that equality from invariance of $x$. Consequently any
matrix implementing the ambient pinned action commutes with the values
of the cocharacter. It normalizes the ambient image, hence also the
intersection describing the Levi image.

On the dual torus the prescribed embedding intertwines the two actions
by `TripleLeviProof.face_coweight_int`. Therefore the normalizing matrix
has exactly the required torus action. `torusPinning` corrects it by
left multiplication by a point of the Levi.
