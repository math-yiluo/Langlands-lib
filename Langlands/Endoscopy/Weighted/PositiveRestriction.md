# Omitting families without inversions

In comparing the enlarged complexes for Mœglin–Waldspurger I.6.3(13)
one may wish to keep only one orbit from each pair of opposite
asymmetric orbits. This construction applies when the sign is constant
under transport on the omitted orbits.

For [positive coordinates](PositiveCoordinates.md), `Selection` specifies
a family of representatives stable under taking preimages and containing
every inversion. `project` restricts the auxiliary coordinates to this
family and `extend` puts one in every omitted coordinate. Their composite
on the smaller family is the identity. On the original auxiliary group
the composite commutes with the action by stability. It preserves the
right term and leaves the left product unchanged because only inversions
contribute to either.

`reduce` gives the resulting enlargement with unrestricted cochains.
`positive` gives its coordinate description, with the inversion product
restricted to the selected indices. After restricting the group action,
`projection` and `inclusion` give maps of complexes in both directions.
For a cycle with auxiliary point one, the [cycle equation](PositiveTransport.md)
identifies the auxiliary cochain with the right term. Hence `restores`
shows that projection followed by inclusion recovers this cycle exactly.
