# Polynomial growth of regularized crossing derivatives

`RealRegularizedCrossingGrowthStatement` gives a Cauchy bound for every
parameter derivative of the affine crossing symbol at zero. For a fixed
center, parity label \(\epsilon\geq 0\), and slope, the bound at derivative
order \(m\) and integer mode \(j\) is
\[
  \frac{m! B}{R^m}(1+|j|)^d.
\]
Here \(R>0\), \(B\geq 0\), and \(d\) are independent of both \(m\) and \(j\).
Applying the theorem at the negated center and slope gives the corresponding
bound for the opposite crossing.

`exists_symbol_bound_on_disk` uses the isolation of the integer lattice to
choose a closed disk in the affine coordinate. Its compact image under the
affine map avoids every denominator root except the one removed by the
regularizing choice. The uniform bounds from `RealMultiplierParameterGrowth`
apply there to the generic or regularized sequence. Reflection preserves the
norm, and the symbol vanishes on the excluded parity class. The resulting
mode estimates on the disk carry over to the derivatives by Cauchy's
inequality.

This is derived from the explicit multiplier formulas in
`RealRegularizedCrossingSymbols` and the compact-parameter polynomial bounds
in `RealMultiplierParameterGrowth`.
