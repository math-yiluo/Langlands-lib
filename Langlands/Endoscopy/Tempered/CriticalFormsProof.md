# The critical quotient and its localization

`Langlands.Endoscopy.Tempered.criticalForms` proves `CriticalFormsStatement`. Apply the component theorem to the determinant presentation. The resulting surjection and the chosen sign projection have the same kernel, so subtracting two raw vectors shows that their fibers agree. Compose a section of the projection with the surjection. Equality of fibers gives injectivity and the desired value on every raw vector. Surjectivity follows by choosing a preimage under the determinant map on signs.

Use this bijection to index the two products on the given global forms. Their component group is the component group of the parameter image itself. The identity isomorphism and the chosen section therefore give `StandardProducts`, and the unitary readout is unchanged. The genericity implication and the identification of the elliptic set are fields of `Identities`.

For the regular range the rotation criterion detects ellipticity on raw vectors. Every quotient class has a representative, so this identifies the image of the range with the full elliptic subset. In the other two cases both ranges are unrestricted. Applying `pureLocalization` with the bijection and this range equivalence gives the stated equalities of component and test maps.
