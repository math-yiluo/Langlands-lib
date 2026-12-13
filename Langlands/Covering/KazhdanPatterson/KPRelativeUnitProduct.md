# Transport and products of weighted unit comparisons

The function `relativeUnitOrbitValue J u ω` sends $x$ to
$ω(x)1_J(x^{-1}ux)$. It is the integrand in `RelativeUnitComparison` before
passing to the quotient. The trivial character gives the ordinary integrand.
The following rules arise from changing coordinates on the power centralizer
in `KPRelativeUnitComparison`.

## Transport

`RelativeUnitComparison.of_equiv` pulls the comparison back along a topological
group isomorphism identifying the test subgroups and the characters. The
preimage under the inverse isomorphism carries the common centralizer onto the
new one. The induced quotient homeomorphism intertwines right translations,
so the image measure is again regular and right invariant. A representative
and the chosen representative of its coset differ by left multiplication by
an element of the common centralizer. This changes neither the character nor
the conjugate. The proof uses the integral formula for a measurable embedding
to change variables in both integrals.

## Products

`RelativeUnitComparison.pi` takes a finite family of second countable locally
compact Hausdorff groups with two-sided Haar measures on the groups and the
centralizers of the ordinary elements. The test subgroup is the product, the
character is the product of the factor characters and each coefficient is the
product of the corresponding coefficients.

An element supported in one coordinate shows that equality of centralizers
and triviality of the character on them descend to that factor. Membership in
the test subgroup is coordinatewise, so the weighted integrand is a product.
The proof takes compatible quotient measures in the factors and uses
`TraceFormula.exists_compatible_piLeftQuotient` to obtain a quotient measure
carried to their product. Independence of representatives and
`integral_fintype_prod_eq_prod` factor both integrals. Multiplying the factor
comparisons gives the desired equality for this measure. The zero measure is
immediate. For every other regular right invariant measure,
`exists_pos_smul_eq_of_rightInvariant_quotient` gives a common positive
rescaling on the two sides. The conclusions use the Bochner integral with
its usual convention for nonintegrable functions.
