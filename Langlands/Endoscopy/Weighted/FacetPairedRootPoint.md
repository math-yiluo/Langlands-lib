# Simultaneous lifting of root parameters at the origin

A torus-equivariant homomorphism from the additive group of root weight
factors through the Chevalley parametrization by a scalar. Its derivative
therefore has matrix that scalar times the first divided power. Evaluation
at any parameter gives the Chevalley root matrix at the same scalar times
the parameter. This proves `matrix_parameter` for arbitrary roots.

`SplitChart.RootParameters` records one such homomorphism for each root
of the split chart and the argument normalizing its tangent. A pinned
Chevalley model gives a choice by the one-dimensionality of the root lines.
Once chosen, these homomorphisms and arguments are independent of the
representation used to prove the lifting property.

`OriginMatrices.lift_root_point` compares the generic and special parameters
for a pair of root maps with normalized tangents. Their first divided powers
come from a single integral matrix, and their normalized tangent matrices
come from another by `OriginMatrices.common_root`. Since the special tangent
is nonzero, an entry of the first matrix is a unit. Dividing the corresponding
entries recovers a common integral scalar. The Chevalley matrix at that
scalar, multiplied in the parameter by any given integer of the separable
closure, specializes to both root points. Apply `OriginMatrices.LiftsPoints`
to finish.
