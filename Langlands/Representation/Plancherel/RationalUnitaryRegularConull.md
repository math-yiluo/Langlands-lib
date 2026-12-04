# Conull regular loci on actual unitary character groups

Waldspurger, *La formule de Plancherel pour les groupes p-adiques*,
VI.4.1(ii), printed pp. 311–313, omits the null pole sets of the rational
operators on the unitary parameter group. The result here supplies the
measure argument for nonzero regular equations in those coordinates.

`ae_finiteLaurentEvaluation_circle_ne_zero` inducts on the number of circle
coordinates. After isolating the first coordinate, multiplication by a
power of that coordinate turns the Laurent expression into a polynomial
whose coefficients are Laurent polynomials in the remaining coordinates.
Its leading coefficient is nonzero almost everywhere by induction. On
those fibers the roots form a finite set and have measure zero. Fubini's
theorem gives the assertion for the product.

`ae_rationalUnitaryRegularRestriction_ne_zero` transports this result to
the actual unitary character group using its canonical torus coordinates
and the Laurent algebra isomorphism. The transported Haar measure is
absolutely continuous with respect to the product Haar measure, so the
same vanishing set is null for any Haar normalization.
