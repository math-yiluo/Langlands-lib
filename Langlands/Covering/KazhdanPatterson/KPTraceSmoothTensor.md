# Smoothness of the covering tensor

`kpTraceSmoothFactors` imposes local constancy at every finite place and
smooth archimedean slices at each infinite place. In the slice condition the
function near a point is written in right translation coordinates. The smooth
function on the infinite adelic matrix group agrees there whenever the local
projection is the specified component of the matrix argument.

`kpTraceTensorFactors.coverTest` derives `IsCoverTestFunction` from these
conditions on the covering factors of `kpTraceTensorFactors`. This is an
internal criterion for the two inputs of the convolution in the trace-class
argument. The proof uses continuity and compact support from `restrictedCover`
and the archimedean and finite-level tensor laws in `KPArchimedeanTensorSmooth`
and `KPPlaceSetTensorLaws`.

At finite places local constancy gives an open equality locus for the values
at $gk$ and $g$. The tube lemma applied along the compact support gives a
uniform identity neighbourhood in $k$. Intersecting with its inverse extends
the equality to points outside the support. Almost everywhere the lifted
level itself works by the transformation and support laws of `kpTraceLevelUnit`.
At infinite places a sufficiently small chart meets the projection kernel
only at the identity.

`kpTrace_test_of_smooth` supplies the extra left invariance in the definition
of a covering test. For a right level $L$, intersect $L$ with all
$g L g^{-1}$ for $g$ in the topological support. The tube lemma for
$(g,y)\mapsto g^{-1}yg$ shows that the intersection still contains a
neighbourhood in the kernel of the infinite projection. Left translation by
the intersection preserves the values on the support by right invariance,
and the inverse translation gives the equality everywhere.
