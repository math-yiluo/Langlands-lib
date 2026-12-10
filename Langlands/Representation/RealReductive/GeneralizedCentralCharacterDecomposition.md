# Generalized central-character decomposition

`envelopingCenterOrbitSpan` is the span of the images of one vector under the center of the universal enveloping algebra. If these spans are finite-dimensional, `generalizedEigenspace_isInternal` gives independence of the simultaneous generalized eigenspaces and shows that they span the module. The proof restricts the commuting central operators to each orbit span and applies simultaneous generalized-eigenspace decomposition there.

On a nonzero joint generalized eigenspace, a minimal nonzero invariant subspace of a finite-dimensional orbit span supplies a common eigenvector. The generalized eigenvalues coincide with its ordinary eigenvalues, so evaluating the central action on this vector proves that they define a complex algebra character.

`maxGenEigenspace_center_eq_iSup` decomposes the generalized eigenspace of one central element into the joint spaces with the specified value at that element. If every occurring character with that value equals \(\chi\), `maxGenEigenspace_center_eq_generalizedEigenspace` identifies this single-operator eigenspace with the full generalized \(\chi\)-space. This is the central decomposition used in the tensoring construction of Knapp, *Representation Theory of Semisimple Groups* (1986), §X.9, Proposition 10.41.
