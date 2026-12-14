# Étale coordinates for the common multiplier comparison

For the product comparison in Clozel (1990), §6.1, pp. 282–285, scalar extension can split both the multiplier algebra and the coefficient algebra. `ChartFactors` gives constructions for either case, starting from a finite reduced algebra over the chart base whose geometric evaluations are fixed by inertia.

The algebra is Artinian. Its residue fields at maximal ideals give product coordinates by `RegularFieldFactors.ofArtinian`. The index type is lifted to the universe of the algebra. Since every quotient map is surjective, each field inherits the inertia condition and the rational prime is a uniformizer.

`scalar` packages these coordinates over an intermediate local field. The scalar map is continuous by linearity over the chart base and it hits the prime uniformizer. It therefore preserves the normalized valuation. `scalarEquiv` keeps track of the intermediate field action.

`unitary` uses a base-linear involution compatible with the original unitary coefficient map. It permutes the factors and induces continuous field isomorphisms by the module topology. At a fixed factor, `exists_sub_not_mem_of_coefficients` shows that the involution acts nontrivially on the quotient. The fixed field thus has index two, and it contains the prime uniformizer. This gives the required unramified quadratic condition. The standard antidiagonal matrix gives a Hermitian integral form. `unitary_conjugation` identifies the resulting coefficient conjugation with the original algebra involution.
