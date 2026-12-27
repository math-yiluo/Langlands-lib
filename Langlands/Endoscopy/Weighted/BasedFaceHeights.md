# Measuring heights relative to a chamber

A representative of a stabilizer coset can affect all the height vertices by the same translation. For truncation averages it is useful to choose measurable vertices without requiring a measurable choice of representatives.

`HeightBlock.MeasurableDifferences` asks for measurable densities and measurable differences between every pair of chamber heights. The property passes to a product by adding the two differences. For `ChamberRestriction.block` the difference is the linear projection of a difference on the selected chambers, multiplied by the degree. This is measurable because the projection between finite-dimensional spaces is continuous.

`HeightBlock.based` subtracts the height at one fixed chamber $P$ from the height in every chamber and uses zero off the chamber set. Under the preceding condition it satisfies `MeasurableData`. All negative height differences between adjacent chambers are unchanged, so positivity is preserved. For each face the projected negative heights change by a common translation, the projection of the original height at $P$. Applying `arthurWeight_add_const` gives equality of the face integrands, hence of the face values, and preserves their integrability. This proves preservation of admissibility.

`LeviBlock.based` therefore uses the same prescribed Levi values by the original descent identities. These conclusions concern volume weights. Equality of individual translated lattice counts would require additional information about the translation.
