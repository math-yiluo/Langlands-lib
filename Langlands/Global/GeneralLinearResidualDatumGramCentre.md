# Singleton interval centres on the Gram contour

For block sizes $d_i+1$, `DatumCentreSpace` is the real hyperplane
$\sum_i (d_i+1)x_i=0$. It is the interval centre space for intervals of length one.

`DatumGramContour.centreEquiv` identifies the real source parameter space with this hyperplane. The linear map `sourceReal` is the transpose of the lift $H$ of projected heights. Expanding the shifted Mellin parameter identifies the source coefficients as
\[
  H^t\sigma + 2\pi i H^t t.
\]
The centring identity `source_centred` puts the real image in the hyperplane. If two real vectors have equal images, `point_eq` gives equal complex character parameters at zero imaginary part. Taking real parts and using injectivity of the spectral chart proves injectivity. For surjectivity, a centred vector pairs with any block height just as it does with its central projection. Since the projection is $\Phi H$, the transpose of $\Phi$ gives a preimage. The proof expands the associated linear functional on the coordinate vectors.

`imaginaryEquiv` includes the Fourier factor $2\pi$. The change of variables `integral_imaginaryEquiv` uses the measurable equivalence underlying this linear isomorphism. The pushforward of Lebesgue measure is additive Haar, hence a fixed positive multiple of any chosen additive Haar measure on the centre space. The result leaves this constant unspecified.
