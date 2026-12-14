# Evaluating an adjacent functional equation

`HasFullBilateralExpansion` requires a single sequence of coefficients to give an absolutely summable bilateral expansion in powers of \(q^{-s}\) for every complex \(s\). If \(q>1\) and the function has a rational continuation \(R\), `HasFullBilateralExpansion.eval` proves that every spectral point is regular for \(R\) and the actual value there agrees with the continuation.

The proof applies `cleared_series_eq` to the numerator and denominator of \(R\). Spectral uniqueness on a right half-plane identifies the entire coefficient sequence after multiplication by the denominator with the finite numerator sequence. Summing this identity at the chosen parameter gives the cross-multiplied value. A vanishing denominator would force the numerator to vanish there too, contradicting coprimality.

`adjacentContinuation_eval` obtains this expansion from `corankOneSliceExpansion` for an everywhere absolutely convergent corank-one integral. Finally, `adjacentGamma_dual_eval` specializes `UnequalRankGammaEquation` to zero rows in both blocks. The actual forward integral is assumed constant \(c\), so uniqueness fixes its continuation. The dual zero-block integral is identified with the dual corank-one integral by `adjacentRank_dualUnequalRankIntegral_eq_corank`. Under convergence at every parameter its value at \(s\) is
\[
  \zeta^{n+1}\,\Gamma(q^{-(1-s)})\,c
\]
whenever that gamma value is regular. Here \(n+1\) is the smaller rank and \(\zeta\) is the scalar of minus the identity on the smaller model.
