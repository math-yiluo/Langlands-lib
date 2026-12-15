# Fourier–Laplace transform on the relative split group

`exists_relativeSplitHeightTransform` chooses dual relative spectral and
height coordinates from the coroot chart and the relative split Haar
formula. It computes the integral of a height profile times the
conjugate of a complex split parameter character. The answer is the
Fourier–Laplace transform of that profile at the negative conjugate
coroot evaluations, multiplied by the positive Haar scalar. At the
parameter with coordinates \(\sigma+2\pi i t\), the transform is
therefore evaluated at \(-\sigma+2\pi i t\).

The proof writes the character logarithm of the split point as the
sum of its coroot coordinates. Coroot evaluation gives the dual
spectral coordinates. Transport of Haar measure along the split
logarithm and the subsequent reindexing into Euclidean space gives
the scalar factor in the integral. The formula holds for all
profiles under the convention for the total Bochner integral.

`mellinHeightCoordinates_relativeSplitSlice` identifies the same
height coordinates in the actual norm-one Levi and compact slices.
The Iwasawa height is additive under left parabolic translation and
the norm-one Levi point has zero character logarithm. Evaluating
against each spectral coordinate then reads off the split coordinate.

These are the change of variables and the character pairing used in
Mellin inversion and the inner product calculation of
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §II.1, pp. 645–647
(`moeglin-waldspurger-1989-residual-spectrum`).

## Spectral coordinates

`IsCorootCoordinateMap` says that evaluating the real spectral map on each enumerated relative coroot recovers the corresponding input coordinate. `exists_relativeSplitHeightTransform_coroot` includes this property in the split transform. It follows from `relativeSpectralCorootChart` by reindexing along the given enumeration. The version `exists_relativeSplitHeightTransform` forgets this additional equality.
