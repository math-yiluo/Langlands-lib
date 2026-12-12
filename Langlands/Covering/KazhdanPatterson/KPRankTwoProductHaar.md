# Haar normalization for the Whittaker product

The product of local Jacquet integrals in Kazhdan and Patterson, *Metaplectic forms*, §II.2, p. 120, requires a comparison of additive Haar measures. This module derives the comparison for arbitrary local measures giving the integer rings volume one at almost all finite places.

`swap` splits an adele into one coordinate and its complement. Haar uniqueness gives a scalar multiple of the product measure. Cross multiplication eliminates that scalar when one replaces a single local factor. `exists_box` constructs a compact neighborhood of zero using the integer rings at finite places and compact neighborhoods at the infinite places. Starting with its indicator, `integral_part` replaces the reference factors one by one, retaining the local volumes as multipliers.

For `Standard` factors, which equal one on the integer rings almost everywhere in the sense of the cofinite filter, the truncated products agree eventually with the adelic tensor restricted to increasing sets exhausting the adeles. `tendsto_part` uses integrability of this tensor to pass to the limit. The multiplier in `exists_tendsto` is the volume of the original box divided by the product of its local volumes. All volumes are positive and finite, and all but finitely many local volumes are one. This gives a nonzero constant independent of the factors.
