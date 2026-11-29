# Compact and Lie actions on real standard jets

`RealStandardJetLieStatement` describes the actions on finite Banach jets
whose group coefficients are given by the exponential of the logarithmic Gram
profile in `RealStandardExponentProfile`. The coefficient of order zero is the
original compact Banach action.

All Gram determinants of an orthogonal matrix are one. The logarithmic profile
therefore vanishes on compact translations, and the jet formula reduces to the
original right translation in each coordinate.

For a jet of compact-finite standard vectors, take a real matrix \(X\) and
differentiate its orbit along \(t \mapsto \exp(tX)\) at zero. Evaluation at a
compact point is a continuous linear map on the Banach carrier. At coefficient
degree zero, the resulting derivative is the original right derivative. At
degree one, differentiating the exponent comparison at shift parameter one
identifies the derivative as `lieIncrement`, the transported shifted Lie
operator minus the original one. Every higher power of the logarithmic profile
has zero first derivative because the profile itself vanishes at the identity.
Differentiating the finite Cauchy sum gives the original Lie action in each
coordinate plus the increment applied to the preceding coordinate, with no
increment in the first coordinate.
