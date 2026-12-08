# An integrable radial weight on the Harris unitary group

For signature \((r,1)\) with \(r>0\), set \(c=\max(1,s)\). The weight `harrisBallEllipticWeight` is \(c^{-2r}(1+\log c)^{-2}\). The parameter \(s\) in `integrable_harrisBallEllipticWeight_last` is the modulus of the bottom diagonal entry of the distinguished matrix. The theorem uses the signature-unitary identity at that place and a two-sided, inversion-invariant Haar measure with the stated measurability and finiteness hypotheses.

The signature norm of the last column gives \(|g_{nn}|^2=1+\sum_{i<n}|g_{in}|^2\). The ball coordinates divide the upper entries by \(g_{nn}\). Their radius is \(\tanh t\) in the split coordinate \(t\), and the column identity gives \(|g_{nn}|=\cosh t\). Inversion invariance, the ball-orbit integral, and the radial integral transform the integral of the weight into a finite multiple of its integral with density \((\sinh t)^{2r-1}\cosh t\) for \(t>0\).

The density is bounded by \((\cosh t)^{2r}\) and cancels the power in the weight. On \(t>1\), the estimate \(\cosh t\ge e^t/2\) gives \(1+\log(\cosh t)\ge t\), so the remaining integral is dominated by \(t^{-2}\). Continuity gives integrability on the bounded interval \(0\le t\le 1\).

The weight is derived from the radial Haar formula in `HarrisBallRadialMeasure`. The exponent \(2r\) matches the exponential growth of its density and the logarithmic power makes the remaining radial tail integrable.
