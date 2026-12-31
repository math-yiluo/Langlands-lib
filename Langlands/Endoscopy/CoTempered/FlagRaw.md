# Removing a scalar from a rational integral family

This is a compact-picture construction for the flag integrals in AGIKMS, Theorem 6.5.1, p. 114. `MeromorphicPair` is the condition of `SameLeviFamily.MeromorphicOn` for a single ordered pair. The construction applies to one arrow before translating its target by the Weyl lift.

`RationalArrow.flatExpansion` writes each flat input as a fixed vector in the compact picture. The polynomial numerator sends this vector to a finite sum of fixed compact vectors with regular coefficients. Extending each output vector at every parameter gives flat sections, and pulling the coefficients back to the parameter space gives entire functions. The operator denominator works for every input.

For an integral arrow with scalar \(s\), `IntegralData.raw` uses the unscaled integral wherever the character belongs to the initial set. In particular `raw_realizes` holds there even at zeros of \(s\). Elsewhere the definition uses \(s^{-1}\) times the continued compact arrow. If \(s\) agrees with the arrow's scalar on the initial set, `raw_regular` identifies the two formulas wherever \(s\ne 0\).

Assume that \(s=a/b\) away from the zeros of the two entire functions \(a,b\), each nonzero somewhere. For compact denominator \(d\), multiplying the raw operator by \(dab\) gives \(b^2\) times the cleared compact arrow wherever \(dab\ne 0\). The product is nonzero somewhere by analytic uniqueness. This proves `raw_meromorphic` without a nonvanishing condition at the initial point. Compatibility of entries from different arrows on a common Levi is a separate issue.
