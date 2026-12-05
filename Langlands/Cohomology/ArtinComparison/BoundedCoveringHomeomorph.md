# The topology of the algebraization of a bounded covering algebra

The theorem `continuous_boundedCoveringPointEquiv` proves continuity of the
point bijection from a surjective finite covering to the complex points of
its algebraization under `FiniteGAGAComparison`. Above an affine base open,
the bijection lands in the complex points of the affine preimage open.
Regular evaluations determine the topology on that chart. The affine
point comparison identifies each regular evaluation with evaluation of a
bounded holomorphic section on the covering. Locally this section is the
pullback of an analytic scalar function along the covering map, so its
evaluation is continuous.

When the algebraization induces a local homeomorphism over the base,
`boundedCoveringHomeomorph` upgrades the point bijection to a
homeomorphism. The composite with the algebraic projection is the
original covering map. Since both projections are local homeomorphisms,
continuity and `IsLocalHomeomorph.of_comp` make the point bijection a
local homeomorphism and hence open. The theorem
`boundedCoveringHomeomorph_over` gives the commuting identity.
