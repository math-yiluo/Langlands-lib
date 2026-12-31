# The quotient coordinates of a matched torus on the cover

This is a lattice calculation for the transport of the refined point in Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations* (2018), §§4.2 and 4.4, proof of Proposition 4.4.1.

Fix the endoscopic torus and its comparison $e$ with a torus in the original group. A `TorusMatch` consists of an isomorphism $u$ from a maximal torus $S$ of the original group to the endoscopic torus, an isomorphism $\bar u$ on the quotients making the square commute, and the condition that $e\circ u_*$ comes from geometric conjugation. All results here take such a match as input.

`coordinates` starts with a cocharacter of the adjoint torus obtained from the preimage of $S$ on the simply connected cover. It maps to the quotient of $S$ by the derived center, applies $\bar u_*$, and uses the integral extension `EndoscopicCenter.extend` to obtain an adjoint coordinate and a coordinate in the torsion-free quotient of the algebraic fundamental group.

`coordinates_map` computes the result on cocharacters coming from the preimage torus. The commuting squares reduce this calculation to `extend_map`. Conjugation preserves the coroot image, so the free coordinate vanishes. The adjoint coordinate is the adjoint quotient applied to the conjugated coroot.

By `CoverDiagram.exists_adjointComparison`, a geometric comparison of the two adjoint tori gives the same answer in the first coordinate on this sublattice. Every adjoint cocharacter has a positive multiple in the sublattice. The product of the two target lattices is torsion-free, so `exists_comparison` proves agreement everywhere, with zero second coordinate. Now geometric conjugation preserves the projection to the adjoint fundamental group. This proves `coordinates_project` without cancelling a multiple in that group.
