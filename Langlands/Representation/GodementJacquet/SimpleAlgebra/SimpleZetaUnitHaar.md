# The multiplicative Haar measure of a simple-algebra zeta integral

For a central simple algebra over a nonarchimedean local field, an additive Haar measure on the algebra gives a multiplicative Haar measure on its unit group. In unit coordinates the density is the inverse of the absolute value of the determinant of left multiplication. This determinant is the reduced norm to the power of the reduced degree. `exists_simpleZetaUnitHaar` uses the Haar density to move the zeta integral to the unit group, recovering the complex reduced-norm power with the original zeta parameter. For coefficients vanishing off units, it gives both the integrability equivalence and equality of integrals.

This implements the measure and norm conventions of Godement and Jacquet, *Zeta Functions of Simple Algebras* (1972), §3, printed pp. 29–31, with the residue-normalized absolute value.
