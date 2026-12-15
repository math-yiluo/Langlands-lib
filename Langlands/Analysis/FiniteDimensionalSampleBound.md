# Contraction relative to finitely many samples

`HasSampleContraction` expresses that sufficiently late functions are pointwise bounded by any prescribed positive multiple of a bound for a fixed initial segment at the same point. The starting index for this estimate is uniform in the evaluation point. This criterion is designed for normalized translates along finitely many torus directions, where the initial point of a translate can vary over a noncompact set.

`hasSampleContraction_of_tendsto` assumes pointwise convergence to zero and a finite-dimensional complex span. Choose a basis from the sequence. In the topology of pointwise convergence on the span, its coordinate maps are continuous by finite dimensionality. Thus the sum of absolute values of the coordinates tends to zero. A bound for the initial segment containing the basis bounds each term in the basis expansion after multiplication by the absolute coordinate.

`exists_common_sample_step` chooses one sufficiently late index for a finite family and takes an earlier index maximizing the sample norm at the given point. `le_of_height_contraction` gives a global bound by induction on a natural number strictly above the nonnegative real height. Each step either has a direct bound or an upper bound by a constant plus half the value at a height at least one lower.

`exists_bound_of_sample_contraction` combines these facts. At each point where the direct bound fails, assume an upper estimate by a bounded error plus a scaled late sample. Assume each earlier sample at that same scale is bounded by a constant plus twice a value at a lower height. Contraction with factor $1/4$ yields the required induction step. The family member, evaluation point and scale can all depend on the point of the height space.
