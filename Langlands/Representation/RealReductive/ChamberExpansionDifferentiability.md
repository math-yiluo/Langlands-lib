# Continuous differentiability on the open split chamber

`chamberExpansionCOne` gives continuous Fréchet differentiability in
the split variable, for fixed compact factors, of an absolutely convergent
chamber expansion whose active exponents have bounded imaginary parts
in every split direction.

The proof transports the expansion to the coordinates of the finite
split basis and applies `polynomialExponentialSeriesCOne`. Inactive
exponents have zero terms and do not enter the sum. The chamber is open
because it is given by finitely many strict linear inequalities.

`exists_imaginaryBound_of_restrictExponents` supplies the bound for a
restriction of active exponents from an expansion with finitely many
leading exponents. Each active exponent differs from a leading exponent
by a real linear form, so its imaginary part in a fixed direction is
bounded by the sum of the finitely many absolute leading values there.
