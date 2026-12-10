# Fourier inversion for compactly supported smooth tests

Let \(T\) be a continuous complex-linear distribution on an open subset of a
finite-dimensional real inner-product space, and let \(\chi\) be a smooth
cutoff supported in a compact subset of that open set. The localized
plane-wave evaluation at \(\xi\) is the value of \(T\) on
\(x\mapsto\chi(x)e^{2\pi i\langle \xi,x\rangle}\).
`compactFourierPairing` integrates a Schwartz frequency test against this
evaluation as a continuous linear functional on Schwartz space.

The Leibniz estimate bounds finitely many derivatives of the cutoff plane
waves by a polynomial in the covector norm. Continuity of \(T\) on tests
supported in the fixed compact gives a bound for the evaluation itself.
Schwartz seminorms absorb that polynomial and leave an integrable negative
power of \(1+\|\xi\|\). This gives both absolute integrability and continuity
of the pairing.

`compactLocalizedDistribution_fourierInv` extends the compact-frequency
identity in `LocalizedDistributionFourier` by density of compactly supported
Schwartz functions. `compactLocalizedDistribution_eq_integral_fourier`
applies this extension to the Fourier transform of a Schwartz test.
