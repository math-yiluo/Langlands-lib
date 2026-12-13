# Local orbital masses on the cover

`CoverInduced.cover_mass` transfers `linear_mass` to a proper, open, surjective projection \(q:E\to\mathrm{GL}_n(F)\) with finite central kernel. It applies to measures on the group and on the inverse images of the parabolic and integral subgroups with the mass-one normalizations in `normalized_factorization`.

The image measures are Haar by properness and `haar_subProj`. The normalizations pass to the images by the formula for a pushforward on a measurable set. Pull the disjoint regions from `linear_mass` back along the composite of the parabolic projection to the base and the block projection. Pull the common neighborhood of \(\gamma\) back along \(q\). If \(x\) lies above \(\gamma\) and \(t_j\) above \(g_j\), then for every \(p=kxk^{-1}\) in the covered parabolic, the class detection property downstairs yields an index with \(p\in Q_j\) and \(kt_j\) in the covered parabolic.

For a test supported in the pulled-back neighborhood, its fiber average vanishes outside the original neighborhood. Apply `orbital_average` to each region, the linear mass identity to the averaged test, and `integral_average` to its total integral. The resulting mass upstairs is the same relative discriminant weight times the original integral. The factor of the kernel cardinality has already been included in the fiber average.
