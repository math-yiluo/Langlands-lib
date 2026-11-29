# Common bounds for the weak constant term and the remainder

The full constant term and every function in the finite weak expansion can start with different degrees of logarithmic growth. Continuity makes the coefficients bounded on the compact parameter set. The triangle inequality gives the corresponding polynomial bound for the difference. The common degree can majorize any given shift order, since the logarithmic height is at least one. The basis functions and difference can use the same constant and degree.

`HasConeShiftEquations.mono_order` allows the translation polynomial to use that common degree as its order. Append zero roots and multiply the annihilator by the corresponding powers of the polynomial variable. Zero satisfies the root inequality at every allowed shift.

These steps combine the growth estimates from Delorme's Proposition 4.1 with the shift equations used for the bound in Lemmas 5.1–5.3.

Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107, pp. 17–20.
