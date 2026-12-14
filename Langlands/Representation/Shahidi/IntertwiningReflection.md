# Reflection and the weak intertwining integral

`reflectedBlock` pulls a representation back by the long Weyl conjugate of inverse transpose. The two reflected blocks in reverse order act through `reflectedLevi` after applying the tensor flip, as one checks on pure tensors. The group homomorphism is continuous by the two projections to general linear groups.

`reflectPairFunction` precomposes a section with the ambient reflection and flips its tensor values. Doing this twice recovers the original section. To transport the intertwining integral, first use the intertwining map on tensor values along the continuous Levi homomorphism, which handles every smooth dual test. Then substitute the measure-preserving radical reflection. The Weyl and radical identities give the original integrand, and the representing vector is the flipped value of the reflected output.

`isLeviLocalCoefficient_of_reflection` applies to two families of sections with membership identified by this involution at every spectral parameter. The nonzero Jacquet value and both stabilized integrals in the equation pull back using `LeviJacquetReflection` and invariance of the paired functional under simultaneous reversal of the functionals and tensor factors. This preserves the rational coefficient and its half-plane, using the same scalar Haar measures in the two orders.
