# The unit orbital identity on the split torus

The unit identity in Kazhdan–Patterson (1986), Corollary 5.4, has a direct
constant-term calculation on the diagonal torus. The predicate
`kpDiagonalIntegralModuloScalars` says that the diagonal entries belong to a
common scalar multiple of the valuation units. An upper triangular product
of a diagonal and a unipotent element is integral modulo scalars exactly
when the diagonal entries are units times a common scalar and the unipotent
element is integral. The same test applies to the diagonal power, since a
ratio with an integral-unit power is itself an integral unit.

On the support of the radical integrands the half moduli are both one.
Factoring off the common scalar leaves an integral diagonal and an integral
radical element. Their canonical lifts belong to the normalized compact
splitting, and the lift at the scalar power gives the central-character
value prescribed on the ordinary side.

The equality of integrands gives `kpCoveredSplitConstantTerm_unit_eq`. When the
diagonal power is regular, `kpTwistedStarMap_diagonalUnits` identifies its
distinguished lift with the corrected star lift. The spherical coset functions
are bi-invariant under their respective compact open subgroups, which gives
continuity and invariance under compact conjugation. Applying the split
orbital descent proves `kpHeckeIntegralIdentity_unit_diagonal` for every
regular right-invariant measure on the centralizer quotient.
