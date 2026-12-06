# Haar measure and coset counts

`measure_preimage_quotient_of_finite` decomposes the inverse image of a
finite set of cosets into its disjoint fibers. Each fiber is a left
translate of the level subgroup. Left invariance of the measure gives
the same summand for every fiber.

For `compactOpenQuotientCount`, let `q` be the left-coset map, let `A`
be finite, and suppose that `e⁻¹(q⁻¹(A)) = q⁻¹(B)`, so that the inverse
image is again a union of whole left cosets. A finite union of cosets
of a compact subgroup is compact, and its inverse image under the
homeomorphism is compact. By the hypothesis and surjectivity of `q`,
the image of this inverse image in the quotient is exactly `B`.
Openness of the subgroup makes the quotient discrete, so `B` is
finite. Evaluating `e₊μ = c • μ` on `q⁻¹(A)` gives the mass of
`e⁻¹(q⁻¹(A))`. The hypothesis rewrites it as `q⁻¹(B)`, and the
finite-coset mass formula applied to both unions gives
`|B| μ(J) = c |A| μ(J)`. Openness and compactness give a positive
finite measure for the subgroup, which can be cancelled. Without the
hypothesis on the inverse image, the count would fail: the inverse
image could meet a coset without containing it.
