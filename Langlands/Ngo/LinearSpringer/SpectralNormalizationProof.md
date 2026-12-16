# Product description of the normalization

`Langlands.Ngo.LinearSpringer.spectralNormalization` proves
`SpectralNormalizationStatement`.

By `spectralOrder` the generic algebra is étale and has dimension $r$.
The structure theorem for étale algebras over a field gives a finite product
of finite separable extensions of $F=k((t))$. Since $O=k[[t]]$ is a henselian
DVR, its integral closure in each field is a DVR with that fraction field.
Separability gives finiteness of each integral closure. Faithfulness and the
domain property give torsion freeness, hence freeness over the PID $O$.
Comparison with fraction fields identifies each rank with the corresponding
field degree.

To restrict the generic isomorphism, map the product of the rings of integers
back to the generic algebra. Its image lies in the normalization by module
finiteness. The map to the normalization is injective because its composite
with the generic isomorphism is the coordinatewise inclusion. For surjectivity,
project an integral element to each field. Each projection preserves integrality,
so the resulting tuple belongs to the product of the rings of integers.

Sum the factor ranks to obtain rank $r$ for the normalization. Apply
`Langlands.CommutativeAlgebra.productDVRValuation` to the compatible
isomorphisms to get both the component bijection and the asserted properties
of the valuations. Each field degree is positive, so there are at most $r$
components.
