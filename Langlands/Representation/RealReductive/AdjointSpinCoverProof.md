# The connected adjoint spin cover

`adjointSpinCover` proves `AdjointSpinCoverStatement`. The construction is an internal reduction of the compact Cartan integrality problem to the sign of a lift of the adjoint action. It uses the real trace form on the full Lie algebra. Central elements act trivially by conjugation, so there is no need to choose a splitting of the compact centre from the derived group.

The Clifford basis gives finite dimensionality and the module topology makes the algebra a topological ring. Equip it with the positive involution from `adjointCliffordDagger`. The subgroup of pairs from `AdjointSpinSubgroup` then has a linear reductive realization. Projection onto the first component is surjective by the lifting lemma. The kernel consists of pairs lying in the two-element set given by the unit and the negative Clifford unit over the identity, hence is finite and central. The unitarity comparison `adjointSpin_maximalCompact` identifies the maximal compact with the required preimage. Both projections are continuous and the second one satisfies the three Clifford identities by subgroup membership.

Finally `adjointSpinCoverReduction` passes to the connected component, supplies the covering property and puts the group back in the universe of the given group. The resulting Clifford map is obtained by restriction along the homomorphism to the full pullback.
