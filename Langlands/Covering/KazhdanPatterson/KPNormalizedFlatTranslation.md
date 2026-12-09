# Right translation of normalized flat intertwining values

`flatBorelRightTranslate` forms the flat value at \(\nu\), translates it on
the right, and removes the height at \(\nu\). Taking the flat value of the
result at \(\nu\) recovers the translated value. The untwisted translate is
the right-translated original section multiplied by the exponential of
the pairing of \(\nu\) with the increment of the logarithmic Iwasawa norms.
The right-translation and height-shift lemmas preserve membership in the
source section space.

`IsKPNormalizedIntertwiningFamily.flatValue_rightTranslation` proves right
equivariance at every point of the normalization strip. The hypotheses
include a covolume-one adelic Haar measure, an inducing character and
exponent, and the ordered root characters with reciprocal characters for
opposite roots and completed \(L\)-functions.

Fix a parameter \(\nu\) and a right translate. On the complex line through
\(\nu\) in the direction \(j \mapsto j\), the untwisted translates arise by
applying the linear map of `KPEisensteinHeightShiftLinear` to the entire
factorial-power map into \(\ell^1\). Point evaluation of the linear map is
continuous by its coefficient-norm estimate. The normalized flat evaluation
is then holomorphic along this line even though the input section varies.
The proof applies Osgood's lemma to evaluation as a function of separate
operator and section parameters. A common local seminorm bound ensures local
boundedness before restricting to the diagonal.

A sufficiently negative real coordinate on the line puts the parameter in
the dominant chamber. Each ordered root has nonzero slope on the line, so
completed values are simultaneously analytic and nonzero at nearby regular
points. In a neighborhood of such a point the normalization formula and
right equivariance of the convergent integral give the asserted equality.
Holomorphic uniqueness extends it across the convex preimage of the strip,
including the initial parameter \(\nu\).
