# Changing torus embeddings and transporting pinnings

`rechart` changes the chosen embedding of each dual torus by inner conjugation
in the dual group. Since such conjugations preserve the matrix L-group,
`DualModel.conj` from `RealizationTransport` provides the dual embedding
condition. For a pair of tori with conjugators `u` and `v`, the comparison
matrix `g` becomes `u g v⁻¹`. The reverse formula proves the converse in the
comparison condition. Combining this construction with `prescribe` gives
`realize_list` for a finite list of requested embeddings.

`splitting_coordinate` identifies the single choice used by a splitting section.
If its embedding is displayed with conjugator `u`, conjugate the section and
all its root homomorphisms by `u` as well. The roots are unchanged by the
root transport in `RealizationTransport`, and matrix entries remain polynomial
under multiplication by constant matrices. The Galois action on the lattice is
unchanged when the cover presentation varies. This transports the splitting
with its original simple roots and their permutation action.

The restriction of a central projection to the dual group is a homomorphism
to a commutative group. It is invariant under all these inner conjugations.
The cocycle rule on the full group shows that conjugating a normalized section
by an element in the kernel preserves normalization. Thus `rechartProjection`
uses the same function as before once a normalized splitting for the new
model is given.
