# The fixed torus of a lattice with finite coinvariants

Let a finite group \(G\) act on a lattice \(N\) with a specified finite
basis. The action on \(N\) gives the action on the cocharacters of the
corresponding split torus over a field \(k\). The group scheme `fixedTorus`
is the simultaneous fixed subgroup, which need not be a torus.

`FixedTorusCoinvariantsStatement` says that if \(N_G\) is finite then
multiplication by \(|G|\) on this subgroup is zero. If \(|G|\) is also a
unit in \(k\), the subgroup is finite and formally unramified over \(k\).
The invertibility condition concerns the whole acting group. In particular
it need not follow from invertibility of the Weyl group order alone.

This is a lattice criterion for the fixed group in `FixedTorusSections`
and `NormalizedPicardInterface`, motivated by the anisotropic locus in
Ngô §§4.8, 5.5 and 5.6. The integral norm factors through the finite
coinvariants and has torsion-free target. Its vanishing therefore kills
the fixed subgroup by the group order via `PowerCoordinates.inclusion_fixedNorm`.
When this order is invertible its torsion in the split torus is étale.
For the marked component one takes \(G\) to be its stabilizer and the
representation to be the restriction of `cameralRepresentation`. The
statement assumes finiteness of the lattice coinvariants directly.
