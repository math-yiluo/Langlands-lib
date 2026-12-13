# Fourier coefficients in the comparison of unitary volumes

The argument is extracted from A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. **113** (1965), [pp. 73–74, (39)–(40)](https://doi.org/10.1007/BF02391774), with the volume interpretation of §53, p. 81. This is the comparison used before (29) in J. G. M. Mars, *The Tamagawa number of ²Aₙ*, Ann. of Math. **89** (1969), p. 573.

`fiberSeries χ c` sums the characters of an additive parameter group with complex coefficients `c`. In Weil's argument the parameter varies over the quotient of the adelic dual of the space of form values by rational points. A rational form value indexes a character, and the coefficient measures the discrepancy between two integrals on that fiber.

`integral_fiberSeries_div_char` recovers a single coefficient. Translation by a point separating two distinct characters forces the integral of their ratio to vanish. The diagonal ratio is one. Absolute summability and invariant probability measure justify integration term by term. `norm_coeff_le` then bounds the norm of the coefficient by any uniform bound on the series.

`mass_eq_of_dilations` allows a family of such series with a common bound. Suppose a selected coefficient multiplied by a scalar tending to zero equals the difference of two real masses times a function with nonzero limit. The coefficient bound forces the product to tend to zero. Uniqueness of limits gives equality of the masses. The uniform bound, the scaling identity and the nonvanishing limit are hypotheses. Establishing them for adelic theta and Eisenstein distributions requires additional results.
