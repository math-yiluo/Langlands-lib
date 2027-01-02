# Global geometric transfer on real K-spaces

Mœglin–Waldspurger, vol. 1, I.5.6–7, pp. 131–135, use duality on stable
geometric distributions with the dual measure line of the group downstairs.
This module constructs the corresponding finite sum on a real K-space before
fixing a semisimple support. The assumptions are the diagram and its
`RawMatches` data, including existence of matching tests on each component,
the root comparison, continuity on the stable regular set and density of
common rows. No system of charts for singular stable classes is required here.

`RealStable.geometric` uses finite projected orbit support. By
`RealStable.mem_geometric` this is equivalent to support over finitely many
stable semisimple classes. In `KOrbital.Component.comp_geometric` the norm
parameters are constructed separately on the component. Geometric parameter
fibers detect finite orbit support by `projectedGeom_eq_fibers`, and
`Parameters.comp_geometric` carries this support across the transpose.
`RawMatches.comp_geometric` applies this to each injection into the K-space
test quotient. The density of common rows implies density for every component.
`KOrbital.mem_geometric` then assembles the supports on the finite family of
components.

`RawMatches.individualAll` uses the common K-space Haar coordinate and the
Haar coordinate downstairs for the elliptic datum. `transferAll` adds these
maps over the elliptic family. `transferAll_pairing` follows by summing the
individual evaluation identities. The pairing separates the measured source
distributions, which gives `mem_ker_transferAll`.

`mem_ker_of_image` assumes the measured projected image assertion of I.4.11(ii)
and coverage of the extended diagram. A stable family belongs to the kernel
exactly when its pairing with the elliptic part of every compatible extended
test family vanishes. Indeed, under these hypotheses the possible elliptic
parts are precisely the transfers. This criterion leaves the description by
induction relations open.
