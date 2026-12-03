# Irreducibility of the cuspidal determinant-band completion

`Langlands.Automorphic.OperatorDeterminantSlice.CuspidalBandIrreducibilityStatement`
concerns the actual adelic action constructed by `adelicCompletion`. Let `S` be a
cuspidal operator realization of `GL_{r+1}` over a number field with compact
adele quotient. Supply its unitary central character and a unitary form `b`
which computes the determinant-band inner product of that realization. The
statement asserts that the whole completion of `b` is nonzero and that its
only closed invariant complex subspaces are zero and the whole completion.

The statement is derived from uniqueness up to a positive scalar of the
invariant forms on `S` (`OperatorRealization.UnitaryForm.exists_pos_scalar`).
The adelic action preserves the Hilbert inner product by
`adelicHilbertRepresentation_realizes`. A closed invariant subspace then has a
commuting orthogonal projection. The identities of the band completion with
the finite and compact actions and with the smooth scalar coefficients allow
the identity plus this projection to define another invariant form on `S`.
