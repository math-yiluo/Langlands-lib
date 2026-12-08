# The Iwasawa decomposition in exponential coordinates

`Langlands.RealReductive.iwasawaDecomposition` proves
`Langlands.RealReductive.IwasawaDecompositionStatement` from
`IwasawaDecomposition`. For every linear real reductive group \(R\), maximal
abelian subspace \(\mathfrak a\) of its self-adjoint Lie algebra subspace,
and regular \(H\in\mathfrak a\), the same map
\((X,Y,k)\mapsto \exp X\exp Y\,k\) defines a homeomorphism and a smooth
diffeomorphism. The space of \(Y\)'s is the positive eigenspace sum of
\(\operatorname{ad}H\). The factors use the vector-space and exponential
charts specified in the statement. This is the \(ANK\) decomposition of
Wallach, *Real Reductive Groups I* (1988), §§2.1.6–2.1.7 and
Theorem 2.1.8(2).

The module takes the equivalence from `RealReductiveGroup.bijective_iwasawaMap`
in `IwasawaProduct` and proves smoothness in each direction. The forward map is smooth by the
smooth exponential and group multiplication. The Cartan diffeomorphism
identifies \(k\mapsto(k,0)\) with the inclusion \(K\to G\), which gives
smoothness of the compact inclusion in the required charts.

For the inverse, local smooth multiplication sections recover the \(AN\)
and \(K\) factors in ambient algebra coordinates. Their values agree with
the global inverse by the trivial intersection \(AN\cap K=\{1\}\).
Applying the continuous linear projection from `IwasawaFactors` to the
\(AN\) factor gives the realized \(A\) factor. The smooth local extension
of the Gram logarithm, followed by multiplication by \(1/2\) and projection
to \(\mathfrak a\), recovers \(X\). The realized \(A\) factor is continuous
as a map into \(G\) by the embedding into the ambient algebra, so the
local Gram logarithm identity can be pulled back along this map.

Left multiplication of the \(AN\) factor by \(\exp(-X)\) recovers the
realized \(N\) factor. The contracting subgroup's local logarithm and
projection to \(\mathfrak n\) then give the smooth coordinate \(Y\).
The ambient coordinate of the compact factor gives smoothness into \(G\)
by the exponential chart criterion for the realized group. The first
projection of the inverse Cartan diffeomorphism gives smoothness into \(K\)
with its specified charts. The three inverse coordinates combine to the
smooth inverse of Iwasawa multiplication. The diffeomorphism supplies the
homeomorphism with the same forward map.
