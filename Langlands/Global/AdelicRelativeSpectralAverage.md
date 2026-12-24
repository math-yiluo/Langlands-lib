# Test averages of symmetric families

`RelativeSpectralData.average_represents` computes the integral of a
smooth family $\Phi$ under a continuous action with the
[component formula](AdelicRelativeSpectralAction.md). If the $i$-th
component is represented by $\sum_j c_{ij}(x)v_{ij}$, then the component of
$$
 \int \varphi(y) A(y)\Phi\,dy
$$
is represented almost everywhere by
$$
 \sum_j c_{ij}(x)\,
 \operatorname{inducedConvolution}_{i e_{r,i}(x)}(\varphi,v_{ij}).
$$
The subscript denotes the imaginary parameter obtained from the relative
chart. The measure for this assertion is the weighted component measure.

The proof first obtains completeness of the symmetric subspace and
finiteness of the component measures on compact sets. The latter rescales
the finiteness of `spectralMeasure` on compact sets, which is
`isFiniteMeasureOnCompacts_spectralMeasure` in
[the transform range module](AdelicRelativeSpectralTransformRange.md).
Association gives a Weyl parameter map and hence a nonzero denominator in
the component weight. The integral exists by continuity and compact support of the
test-weighted orbit. In `fibre_integral` the continuous linear projection
from the symmetric subspace to one coordinate of the Hilbert sum allows
the use of the [vector-valued integral formula](AdelicRelativeSpectralBochner.md).
Transferring the component identity to the weighted measure gives the
integral of the fibre orbit almost everywhere. Applying
[`average_sum`](AdelicImaginaryInducedIntertwining.md) to the finite
representative of $\Phi$ yields the stated formula.
