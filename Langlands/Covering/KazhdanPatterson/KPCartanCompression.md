# Coefficient decay on the positive covered Cartan lattice

`kpPositiveCartan` restricts `kpCartanLattice` to natural coordinates.
`kpCartanLattice_dominant` places its values in the covered diagonal
torus, giving `kpPositiveCartanTorus`. The character `kpCartanNormalizer`
is the inverse half modulus of the lifted Borel evaluated on this monoid.

Suppose $\pi$ is smooth and square integrable modulo the actual center.
Write $t(d)$ for the lattice element with coordinates $d$ and $q_i$ for
the inverse half modulus on $t(e_i)$. Assuming $|q_i|^2>1$ for every generator,
`kpPositiveCartan_coefficient_bound` gives, for each vector and each smooth
dual vector, positive constants $C,a_i$ such that

$$
 |\ell(\pi(t(d))v)|\le C\prod_i a_i^{d_i},\qquad a_i^2|q_i|^2<1.
$$

The proof uses the compression argument of `kpCasselmanSufficiency` with
the Borel for every generator. The global uniqueness of the ordered factors
follows by projecting to the linear group, applying `BlockShape.iwahoriProduct_injective`
at the full subgroup and recovering both lifted radicals from their projections.
The middle factor then follows by cancellation.

A common compact open subgroup fixing both vectors has an Iwahori
factorization for which all lattice translations are weak contractions.
They commute with the covered torus. `Jacquet.norm_closedInverseHalfCharacter_sq`
identifies $|q_i|^2$ with the index governing the cell volumes. By
`hasStrictLocalSpectrum_of_geometricCellVolumes` the scaled compressions have
strict spectrum. Finally `exists_weighted_coefficient_bound_of_compression`
combines these simultaneous bounds on the generators.
