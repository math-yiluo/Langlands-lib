# Compact regularity at a Cayley wall

`ParabolicPair.LiftsCompactRoots J` says that every compact root of the zero
Levi is the restriction along the real linear map `J` of a compact root
of the ambient group. This is a weight restriction criterion derived from
`exists_sortedWeightBasis_kAlgebra`. The lemma `liftsCompactRoots` proves
it when `J` realizes the inclusion of Lie algebras in the ambient algebra
and the target is a compact Cartan with a positive system.

The inclusion of the complexified Levi Lie algebra preserves the compact
part, by the skew-adjoint condition on real elements and extension of
scalars. Include a nonzero vector of the compact Levi root space and expand
it in the ambient compact weight basis. On any nonzero coordinate the
eigenvector equation identifies the restricted basis weight with the given
root. In particular that weight is nonzero. Its basis vector belongs to
the compact part, so it is a compact root.

Apply this criterion to `wallLeviTangent`. When the ambient form vanishes
on the wall normal, `corootVector_wallLeviForm` identifies its dual vector
with the image of the Levi dual vector. Evaluating the lifted root on that
vector preserves the pairing, so regularity on compact roots descends.
For connected ambient groups, integrality after subtracting the half sum
of positive roots makes the form imaginary. Zero pairing with the wall
root then gives the required vanishing on the normal. The Cartan form
equivalence transports the conclusion to the identity component.

`exists_adjacentSum_of_regularOnCompactRoots` applies this result to
`exists_adjacentSum_wallLeviLimit`. Assume connectedness and the real
points hypothesis, a real root triple with compact inverse Cayley Cartan,
the indicated split part of the parabolic and a finite quotient by the
wall extension. The wall root is simple and is removed from the positive
system to give the other roots. For a dominant, shifted integral parameter
on this wall, regular on all compact roots, there exists an admissible
unitary wall coefficient whose normalized induction at zero is the
orthogonal sum of the two specified adjacent unitary fine limits. The
connected Levi parameter is nondegenerate by the regularity just proved.
The conclusion concerns the constructed coefficient and does not require
it to be irreducible.
