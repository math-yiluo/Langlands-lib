# Normalizer comparison for paired geometric transporters

`pairedNormalizer` chooses models at the origin for two charts normalized by
the same words as one split chart. For every pair of matching transporters
in restrictions, consider the two Galois coboundaries for a common tame
operator, with matching torus corrections on both sides. If the first
corrected point is the generic point of an integral section, the second has
an integral section with the same reduction.

Choose the two models by `OriginMatrices.exists_paired_origin`. Fix the
same normalized root parameters in the split chart for both models. For
opposite roots $a,b$, write $q(a)$ for the coefficient in the bracket
of their chosen split vectors relative to the coroot of $a$. The bracket
comparison for normalized charts provides an integer $m$ invertible in the
generic and special fields, with this bracket relation in both charts.
The special coroot vector is nonzero, so the image of $m$ is $q(a)$ even
if the integer was chosen using a different generic field.

For a normalized reflection in a subsystem, the restriction carries the
bracket relation to that subsystem. The positive parameter has the chart
tangent by definition, and `Chart.opposite_tangent` identifies the scaled
negative tangent. Thus the three letters have parameters $1,-1/m,1$ in
the normalized root coordinates. The middle parameter is integral because
$m$ has nonzero residue. Compose the root maps with the pinned inclusion
and use `OriginMatrices.lift_root_point` for each letter. Their product
reduces to the split word at $1,-1/q(a),1$. This proves `LiftsScaled` for
the same family of points on both sides. Finally `partner_coboundary` applies
the common word calculation and the torus comparison.
