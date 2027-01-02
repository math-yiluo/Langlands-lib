# Co-tempered packets at degree zero

This is the degree-zero case of the packet argument for AGIKMS §5.4,
pp. 102–103, with the full and connected conventions of §1.6,
pp. 21–22. It uses the tempered relations and multiplicity freedom in
the given range and the duality of the geometric operators. `ZeroRank`
asks for split torus rank zero on the connected chart when the group
is outside the full even orthogonal case.

At a full even orthogonal key, degree zero forces the split index.
The endpoint model gives the identity Aubert dual and sign one.
For a connected chart the rank-zero case of `planeConstituent_dual`
gives the same conclusion. There is only one parameter class of degree
zero since matrices on the empty index set agree. Thus the swapped
tempered source is the original key, with a canonical identification of
occurrences preserving the underlying labels.

The block multiset is empty by the dimension formula. The quotient of
the component group is trivial and the beta factor equals one.
`zero_assignment` therefore identifies the packets including every
pairing and proves the sign identity. `zero_characters` obtains the
prescription using the virtual calculation for the geometric operators.
It uses the old tempered relations at the identified key and applies
`localIndex` to pass to point normalization, retaining multiplicity
freedom.

`zero_principal_of_character` needs only the first tempered identity
at the degree-zero key. Its specialization `zero_principal` obtains
this from the tempered range. The proof takes the actual extended trace as the twisted
distribution. The tempered first relation and the connected packet
formula give the normalized virtual comparison without a separate
trace detection argument. `zero_comparison` assumes `ZeroRank` for
every degree-zero key. The degrees of the ordered factors add to zero,
so each has empty blocks and is co-tempered by its presentation. Applying
the same assignment at both factors gives their connected values in
positive then negative order. Substitution into the tempered second
relation, the correction identity and cancellation of the two nonzero
beta factors give the ordered virtual comparison.
