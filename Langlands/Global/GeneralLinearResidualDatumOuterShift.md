# Centring the residue for the two extreme slots

`HasRegularPlaneSegment` requires one open set of holomorphy for a family
of coefficients, containing all complex points with real coordinates
on the segment between the given real slot vectors. A polynomial bound
with common constants must hold over the segment. The open set may
narrow at large imaginary parts.

`entry_eq` proves equality of the two grouped plane entries for a chart
matching the ranks and a smooth compactly supported profile. For distinct
centres take the unit direction along the segment. The real parts in the
resulting complex strip are the real slot vectors of the intermediate
centres, so `HasRegularBlockStrip.of_holomorphic` applies. Its shift
identity gives the equality. On the initial plane continuity implies
measurability and `one_add_norm_planeParameter_le` gives a polynomial
bound in the imaginary variables. When the initial centre is zero,
`mem` applies the weighted kernel integrability theorem and the centred
plane identity to obtain membership in the interval Gram span, subject
to the span's condition on single intervals.

For a dominant numerator, `residue_segment` takes the quotient by the
cofactor on the intersection of the numerator's open set and the
nonvanishing locus of the cofactor. When both real vectors lie in
`InDominantResidueRegion`, the estimates of `segment_bounds` give a
uniform positive denominator bound and a polynomial numerator bound
on every plane in the segment. Thus the quotient satisfies
`HasRegularPlaneSegment`.

`IsPathJump.mem_of_extremes` applies this to a jump from the first
singleton to the last on an ordered path, assuming a dominant numerator.
`dominantWall_of_crossingChart` identifies the strictly decreasing real
vector and the gap of one on the raised chart. The join has one interval
of length two. By `dominantRegion_zero_of_double` both ends of its
centring segment satisfy the required inequalities, including when
there are other repeated labels. `joinedBlockEntry_eq` identifies the
jump with the grouped cofactor quotient times $2\pi\sqrt{1/2}$. The
centred span result applies, since the chart labels give matching ranks
and imply a common class if only one interval survives. The span is
closed under the scalar factor. This calculation handles the specified
jump individually.
