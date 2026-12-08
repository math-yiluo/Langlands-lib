# The Weyl integrand on a contracting block chamber

`KappaJacquetChamberWeylStatement` compares the ambient and Levi Weyl
integrands at a regular block diagonal element. The element must split over
a local field extension along a closed embedding that preserves valuation
comparisons. The eigenvalues have the same valuation within each block, and
the valuations increase across blocks. The formula uses compatible quotient
measures whose centralizer Haar measures correspond under
`leviCentralizerEquiv`. It allows an arbitrary ambient Haar measure and gives
the volume of the standard maximal compact subgroup for that measure as an
explicit scalar.

The inputs are supplied local twisted character values for an admissible
representation and its admissible normalized Jacquet module. The associated
orbital integrals use the determinant character on the group and its
restriction to the Levi. The Levi orbital integral evaluates the
determinant-weighted parabolic constant term.

`weylDiscriminant_eq_block_prod_inv_modulus` rewrites the absolute ambient
discriminant as the product of the absolute block discriminants times the
inverse of the actual parabolic modulus. In `kappaJacquetChamberWeyl`, the
algebraic discriminant factorization and regularity then identify the
absolute relative discriminant with that inverse modulus. Conjugation
invariance of the relative discriminant makes its inverse square root a
constant in the radical change of variables. Weighted orbital descent
contributes that inverse square root and the compact volume. The normalized
Jacquet character comparison contributes the positive square root of the
modulus. Multiplying both factors by the absolute relative discriminant gives
one. If the determinant character is nontrivial on the centralizer, the
centralizer equivalence gives the same obstruction in the Levi and both
orbital integrals vanish by definition.

The argument uses the chamberwise Casselman comparison and the radical
Jacobian from the proof of Proposition 2.1 in Laurent Clozel,
*The fundamental lemma for stable base change*, Duke Mathematical Journal
61 (1990), §2.1, pp. 261–262. The determinant weighting enters through the
weighted orbital descent formula and the determinant-twisted Jacquet
character relation.
