# Coefficient conjugation on the depth Lie lattices

For a special-torus apartment lift over the maximal unramified field,
`genericLieGaloisConjugate_mem_moyPrasadDepthLie` proves stability of
the depth Lie lattice under every coefficient automorphism over the
base field.

`genericLieGaloisConjugate_mem_baseChangeUnramified_lieLattice` treats
the Lie lattice of the unramified base change of an integral model over
the integers of the base field. An element of this lattice is the
generic value of an integral tangent vector of the base-changed model.
The restriction of the coefficient automorphism to the integers of the
maximal unramified field acts on that vector, and
`IntegralModel.lieMap_coefficientConjugateLie` identifies its generic
value with the conjugate. The private lemma
`fixedFieldIntegerAlgAut_algebraMap` records that this restriction is
compatible with the inclusion of the integers into the field. The private
theorem `baseChangeAffineHom` proves the affineness of the base change of
the group to the unramified closure; it supplies the private local
instance `galoisTransportBaseChangeAffine`, needed by the imported
constructions.

For the depth lattice, the descended smooth model supplied by
`ApartmentLift.exists_minimalCongruentMoyPrasadModel` has, after
unramified base change, the same integral points as the chosen
depth model. The extension criterion for smooth homomorphisms over
the strictly Henselian integers identifies their Lie lattices, and the
previous lemma applies. The additive map `genericLieGaloisMap` expresses
this same action on the generic Lie algebra.

This is the Lie lattice consequence of unramified model descent in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
§9.8.2, with the lattice convention of §13.3.1.
