# Existence of Iwasawa coordinates

`RealReductiveGroup.nonempty_iwasawaCoordinates_of_jointEigenspaces` constructs Iwasawa
coordinates for an arbitrary linear real reductive group. A maximal
abelian subalgebra inside the self-adjoint subspace exists by
finite-dimensionality. The trace form for the ambient involution
restricts to an inner product on the real Lie algebra. The adjoint
actions of the elements of the abelian subalgebra are symmetric for
this inner product and commute.

Their joint eigenspaces span the Lie algebra and form an independent
family. Thus only finitely many nonzero joint weights occur. Each is
a linear form, as follows by evaluating the adjoint actions on a fixed
nonzero vector in its joint eigenspace. Choose an element outside the
kernels of these forms. Every adjoint action of the abelian subalgebra
has range contained in the range of the action of this element.
Symmetry then identifies the latter action's kernel with the common
kernel of all the actions. This gives the restricted regular element
required by `iwasawaDecomposition`, whose homeomorphism supplies the
coordinate witness.

The construction supplies the choices in the `ANK` form of the
Iwasawa decomposition in Wallach, *Real Reductive Groups I* (1988),
§§2.1.6–2.1.7 and Theorem 2.1.8(2), pp. 44–46.
