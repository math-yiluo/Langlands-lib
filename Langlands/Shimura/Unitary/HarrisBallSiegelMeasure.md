# The invariant ball measure in a Siegel domain

The fractional map `harrisBallToSiegel` has coordinates \(w_0=(1+z_0)/(1-z_0)\) and \(w_i=z_i/(1-z_0)\) for \(i>0\). Its image is the region where \(\operatorname{Re}w_0-\sum_{i>0}|w_i|^2>0\), and `harrisSiegelToBall` gives the inverse.

`HarrisBallSiegelMeasureStatement` compares the two measures. Multiplying `harrisSiegelHeight` by \(|1-z_0|^2\) gives \(1-\sum_i|z_i|^2\). The real Jacobian of the fractional map contributes the reciprocal \((n+2)\)-nd power of the same squared modulus and the squared modulus of the constant matrix determinant. The first factor cancels the corresponding factor in the Siegel density.
