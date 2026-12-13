# The archimedean subgroup of the adelic cover

`kpPureArchimedeanProjection` restricts the infinite projection to the
kernel of the finite projection in `KPFiniteSliceExpansion`. It retains the
whole coefficient group, even when the archimedean places are numerous.

`KPPureArchimedeanCoverStatement` concerns any number field, positive
degree parameter, matrix size and finite abelian coefficient group with
restricted product data as in `KPNumberFieldAdelicGL`. Assume the local
extensions are topological groups, the lifted levels are open almost
everywhere and every local projection is a local homeomorphism. Use the
subspace topology from the adelic quotient construction. Then the
projection onto the infinite matrices is a surjective local homeomorphism
with finite central kernel. Its domain is Hausdorff and second countable,
has finitely many connected components and has inversion-invariant Haar
measure for any choice of Borel measurable structure and Haar measure.

This is an internal application of the finite-cover construction in
`CoverLieGroup` to the real reductive group `infiniteAdelicGLRealReductive`.
The projection is the pullback of `kpNumberFieldAdelicProjection` along
inclusion of the infinite factor. The finiteness of the component set
and the Haar invariance are the geometric and measure hypotheses used
when turning smooth character tests into squared norms for the discrete
moment comparison. The statement imposes no splitting at real places and
makes no assertion about the multiplicities of representations.
