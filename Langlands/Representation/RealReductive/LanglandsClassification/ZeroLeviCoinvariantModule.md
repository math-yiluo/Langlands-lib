# Ordinary coinvariants and their scalar quotients as zero Levi modules

Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition, Chapter IV,
Lemmas 3.3–3.4, printed pp. 81–83, use ordinary nilradical
coinvariants with the residual actions of the Levi and its split
component. `GKModule.zeroLeviCoinvariantModule` equips the
ordinary coinvariants with the Harish-Chandra pair action of
the zero Levi.

The proof uses the quotient formulas for the compact and Lie
actions. The inclusion of the zero Levi transports its compact
orbits, scalar coefficients, tangent curves and adjoint
action to those of the original group. Compact finiteness,
continuity, the tangent derivative identity and covariance
then follow by lifting a vector to the original module.

The compact zero Levi centralizes the split component, and the
zero Levi Lie algebra commutes with it. These identities descend
to the coinvariants, so the relations imposing a prescribed
normalized split character are stable under both actions.
`GKModule.splitCharacterCoinvariantModule` takes the quotient by
these relations. Its projection is a zero Levi intertwiner.
