# Absolute logarithmic series with holomorphic parameters

`HasLogarithmicParameterExponentialPolynomialForm` describes one monodromy
block whose logarithmic polynomial has amplitudes holomorphic in both the
parameters and the exponentiated coordinates.

`hasLogarithmicParameterExponentialPolynomialForm_of_clearedAmplitude` applies
the positive monodromy powers to undo the precomposition in
`logarithmicMonodromyAmplitude`. Expanding those powers by
`monodromyTuplePower_eq_sum` gives the finite binomial polynomials. Division
by the clearing monomial subtracts its degree from each coordinate of the
base exponent.

`HasLogarithmicParameterExponentialPolynomialForm.exists_absoluteSeries`
applies `hasHolomorphicParameterPolydiscTaylorSeries` to each amplitude.
Combining the finitely many absolute Taylor sums gives the sum of the
logarithmic series at each parameter and logarithmic point. The Taylor
coefficients remain holomorphic in the parameters.

These are parameter versions of the monodromy expansion and Taylor
arguments in `HolomorphicSystemLogPolynomials` and
`HolomorphicSystemAbsoluteSeries`. They implement the use of holomorphic
amplitudes in the expansion method of Casselman and Miličić, *Asymptotic
behavior of matrix coefficients of admissible representations*, Duke
Math. J. 49 (1982), §5.

`exists_normalSeries` also gives a summable majorant on each compact
parameter set for each fixed logarithmic argument. At this argument
the exponential and binomial factors are constants. Multiply the
Taylor bounds by their norms and add over the finite binomial sum.
