# Central block scalar powers in a covered Levi

Let \(A\) be an abelian coefficient group killed by \(e\), and let
the central extensions of the blocks of \(B\) be compared with the
ambient cover by a block Levi cocycle map. For a unit \(a\),
`coverScalarPower` takes the \(e\)-th power of the unit-coefficient
lift of the scalar matrix \(aI\). The definition
`coveredLeviBlockScalarPower` places this power in the covered Levi
through the individual block inclusion.

The projection of the resulting element is the scalar matrix
\(a^e I\) in the indicated block and the identity in the others.
The lift of \(aI\) commutes modulo the coefficient kernel with the
covered Levi, so its \(e\)-th power is central there. If conjugation
in the base group sends the scalar supported in one block to the
scalar supported in another, conjugation by any lift sends their
powers to one another in the cover. The proof uses
`pow_eq_of_map_eq_of_central_kernel` since lifts of the same matrix
differ by a central coefficient killed by \(e\).

`IsGenuineMetaplecticTensorProduct.blockScalarPower_action` transports a
scalar action on the chosen block to the metaplectic tensor product.
The projected determinant is an \(e\)-th power, so the test lies in
the determinant-power subgroup. The comparison
`coveredLeviPowerEquiv_projection_mulSingle` gives its action on the
power-restricted tensor as the given block operator tensored with the
identity in every other slot. The nonzero intertwiner in the tensor
criterion carries a vector with nonzero image into the corresponding
eigenspace. The difference between the block power action and the scalar
operator intertwines the covered Levi action by centrality. It has a
nonzero kernel, so irreducibility makes it zero.

This is a consequence of the covered Levi and power-tensor constructions
in `CoveredLeviIndividualBlock` and `GenuineMetaplecticTensorProduct`.
It gives test elements for distinguishing determinant twists in the
cuspidal tensors used in Kaplan, Lapid and Zou, §4.2 and Proposition 7.2.
