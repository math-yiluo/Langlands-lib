# Extending a scalar character and its application to a covered block tensor

`exists_character_of_scalar_restriction` is a general statement. Let an
abelian group map into a group, and let a nonzero representation of a
subgroup be such that every element of the abelian group mapping into the
subgroup acts by a scalar. Then these scalars are the restriction of a
complex character of the whole abelian group. The scalars form a character
on the preimage of the subgroup because they act on a fixed nonzero
vector. Divisibility of the complex units extends it from that subgroup
of the abelian group.

The corresponding block-tensor theorem `exists_compatible_coveredLeviBlockPowerTensor` in `KPMultisegmentCentralCharacters` gives a compatible character of the actual
centre of the cover for the determinant-power subgroup of a covered block
Levi. On their intersection the external tensor of irreducible blocks acts
by scalars (`exists_scalar_coveredLeviBlockPowerTensor`). This uses the
diagonal law of the cocycles through the torus pairing and the description
of the radical of the pairing by \(e\)-th powers. A pure tensor of
nonzero vectors is nonzero, so the tensor is a nonzero representation.
The resulting character of the centre is compatible with the tensor in the
sense of `CentralCharacterCompatible`.

This supplies the compatible central character in the construction of the
metaplectic tensor product of Kaplan, Lapid and Zou, §4.2: the
compatibility condition (4.7) of Remark 4.8 (printed p. 1065). It is used
to choose a realization of a subsegment independently of the original
segment.
