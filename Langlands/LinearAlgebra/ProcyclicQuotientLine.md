# A stable line above an open subgroup of a procyclic quotient

`exists_stable_line_of_procyclic_quotient` is the representation-theoretic
step of Laumon's tame dévissage in (2.5.1)–(2.5.3), pp. 165–167. It applies
to a nonzero finite-dimensional representation of a compact group over an
algebraically closed field with Hausdorff topology, with continuous
matrix coefficients. The kernel of the map to a compact Hausdorff
procyclic group must act by commuting operators, and the theorem takes
a lift of a dense cyclic generator.

The first nonzero subspace in
`Representation.exists_filtration_isIrreducible_restrict` is minimal
among nonzero kernel-stable subspaces and is stable under a positive
power of the lift. The eigenspace of each kernel operator on this
subspace is preserved by all kernel operators. Minimality makes that
operator scalar on the subspace. The span of any nonzero vector is then
kernel-stable, so the subspace has dimension one.

The stabilizer of the line is closed because membership is tested by
the vanishing of the continuous matrix coefficients belonging to
linear forms that annihilate the line. The image of the stabilizer in
the procyclic group is compact and thus closed. It contains the powers
of a positive power of the chosen generator. By density and
continuity it contains all powers with that exponent, which form
an open subgroup. Since the stabilizer contains the kernel, it contains
the inverse image of that open subgroup.
