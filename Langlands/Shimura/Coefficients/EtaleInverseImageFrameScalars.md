# Scalar projections evaluated after étale inverse image

The comparison for étale restriction of a constant sheaf commutes with the
constant scalar restriction comparison. Both composites agree on the
sheafification unit of the constant presheaf.

`inverseImageScalarProjection` pulls back a map out of tensor extension
and uses the scalar interchange isomorphism to put tensor extension on
the pulled-back source. Over an étale base map, the interchange
identifies the tensor unit with restriction of the original tensor unit.
Applying `constantAssociatedExtendScalarsComparison_unit_map_sectionEvaluation`
on the projected chart gives the evaluated adjoint coefficient map.
