# Normalized face extraction on an affine face ray

`AffineFaceRaySamplingStatement` gives fixed sample shifts and weights for
an open ray and a selected neutral exponent. The same shifts work at any
fixed affine offset of the ray. The limit is the selected coefficient
of the affine ray polynomial multiplied by the exponential of the
exponent minus the half-sum of roots at the offset.

An affine ray eventually satisfies all of the face expansion's convergence
inequalities. Expanding the exponent at its affine offset gives a constant
factor in its polynomial. The spectrally separated terms outside the
neutral set have an exponentially decaying tail. The finite shift extraction
therefore applies with the same frequencies regardless of the offset.

This is the affine-ray form of the normalized face coefficient extraction
in Langlands, *On the classification of irreducible representations of real
algebraic groups*, §4, equations (4.3)–(4.5).
