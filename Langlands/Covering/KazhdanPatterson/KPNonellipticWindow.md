# Nonelliptic window integrals

`HasZeroKPNonellipticOrbits` requires the orbital integral to vanish at each
good regular semisimple element whose projection is nonelliptic, for every
quotient measure compatible with the specified Haar measure and a two-sided
Haar measure on the centralizer.

`integral_kpNonellipticWindow_eq_zero` applies this condition to an
anti-genuine function paired on the determinant window with a genuine class
function vanishing at regular elliptic elements. Assuming the product is
integrable, its integral is zero.

This follows from `kpWeylIntegrationFormula`. Restriction to the window
preserves anti-genuineness. Choose Haar measures on the torus preimages and
use `orbitalIntegral_kpWindow_mul` to take the window and class function out
of each orbital integral. On good regular points either the class function
vanishes or the orbital integral vanishes by hypothesis. All remaining points
have zero integrand in the Weyl formula.
