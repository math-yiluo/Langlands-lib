# The group-equivariant Wigner homotopy

`equivariantWigner` proves `EquivariantWignerStatement`. It extends the
Lie-relative argument of `WignerLemma` to
`HarishChandraPair.tensorCohomology` by supplying the group equivariance
needed for a primitive of a positive-degree cocycle.

The tensor group action transports `wignerOperator` and the tensor Lie action
by the adjoint action. Invariance of the Casimir tensor gives two identities
by bilinearity. Applied to the product of those two operators, it makes the
Casimir difference commute with the group. Applied to the Wigner operator
and insertion into a cochain, it makes the Wigner homotopy preserve group
equivariance. The inverse Casimir difference commutes with the group and the
Lie algebra by injectivity of the Casimir difference.

In positive degree the inverse composed with the Wigner homotopy gives a
relative, group-equivariant primitive of a cocycle by the homotopy identity.
The degree-zero identity forces a cocycle itself to vanish. These are the
contraction steps of the Casimir comparison underlying Borel–Wallach,
Theorem I.5.3(ii).
