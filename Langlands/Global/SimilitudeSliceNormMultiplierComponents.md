# Real and finite components of the slice norm-multiplier map

`rationalNormMultiplierAdelicProductEquiv` splits the adelic target into its
real and finite coefficient points. It uses `AdelicGroupPoints.split`, the
affine norm-multiplier target equivalence, and change of coefficients from the
infinite rational adeles to \(\mathbb R\).

`rationalNormMultiplierSliceMap_components` and
`rationalTwistNormMultiplierSliceMap_components` evaluate the two slice maps
in these coordinates. For a finite similitude with multiplier \(c\), the
inverse of `characterNormOneSliceEquiv` keeps the finite point and multiplies
the real point by the positive scalar \(\sqrt{|c|_f^{-1}}\), where \(|c|_f\)
is `IdeleAbsoluteValue.finiteValue`. Naturality of the scheme map gives the
real and finite evaluations, and naturality in the real coefficient algebra
identifies the real evaluation with the pointwise norm-multiplier map.
