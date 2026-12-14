# Determinant norm coordinates on the adelic cover

`kpTraceCoverSplit` identifies the adelic covering group with the product of the positive real units and the quotient by the lifted split centre. Its first coordinate is the determinant norm of the projection and its second coordinate is the quotient map.

The result uses positive rank and a finite coefficient group killed by the covering degree. `exists_kpSplitCentreLift_eq_range` supplies a lift of the scalar section with image equal to the lifted split centre. The determinant norm on that section is the identity. Applying `exists_kpTraceSplitEquiv` to the two coordinate maps and this section gives the continuous group isomorphism.

`kpTraceCoverSplit_average` applies `kpTraceSplitAverage_apply` to express the normalized test as an integral over the lifted section, in the form `kpTraceIsSplitAverage` used for the trace class criterion. `kpTraceCoverSplit_antiGenuine` moves a central coefficient past the section, applies `restrictedTensor_inl_mul` for the inverse coefficient character, and takes the resulting constant outside the integral.
