# Parity on component constituents

`CorootFamily.HasParity` requires the test `HasCorootParityVector` from
`CayleyCorootDescent` at every root of the family. The vector can depend on the root.
For an irreducible unitary coefficient, `tail_hasParity` passes these tests to
every irreducible constituent on the component pair after the first coroot step.

Assume the split part of the inducing pair $P$ is the full split part of the
Cartan. Each element of its zero Levi fixes every coroot under the adjoint action.
Thus `commute_corootSign_of_adjoint` proves centrality of any lift of the sign
to the zero Levi. By `central_action_of_eigenvector` in `CayleyWallConstituent`,
a single nonzero parity eigenvector gives the same scalar action on every vector.

Take another pair $Q$ whose split part is the first coroot line. For a remaining
root the sign in the connected zero Levi of $Q$ has the same ambient value as
the given lift in the zero Levi of $P$ by `tail_corootSign`. Transport across
`zeroLeviParabolicCoefficientEquiv` and `componentPair_zeroLevi` therefore
places this sign in the coefficient group of the component pair. The scalar
agrees by `tail_corootParitySign`. Apply the equivariant linear isometry of
`IsComponentConstituent` to see the scalar identity on any nonzero vector of
the constituent.
