# The complex Lie algebra in the Harris matrix chart

`complexLieChartEquiv` identifies the complexified Lie algebra of the
rational similitude group with `HarrisLieAlgebra` in the signature
charts. A real tangent vector \(X\) has matrix coordinate
`D.realMatrixEquiv C X` and multiplier coordinate \(\nu'(X)\), determined
by \(X+X^*=\nu'(X)1\). This equation is preserved by the real matrix chart
and characterizes the image of the real tangent space. Brackets have
zero multiplier coordinate, and the matrix coordinate preserves
commutators.

The map on the complexification extends this real-linear map. Every
tensor is a sum \(1\otimes X+i\otimes Y\). If its image vanishes,
conjugation for the real matrix form changes the sign of the imaginary
term, so the real and imaginary terms both vanish. Injectivity of the
real matrix chart then gives \(X=Y=0\). Surjectivity uses
`harrisRealForm_span`, and `complexLieChartEquiv_image_realForm` identifies
the original real form inside the complexification.

The construction is derived from the similitude Lie algebra and the
signature charts of `SimilitudeArchimedean` and the real form of
`HarrisTangentCurves`.
