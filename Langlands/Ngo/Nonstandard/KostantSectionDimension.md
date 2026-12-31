# Dimension of the split Kostant coefficient space

For the split coefficient spaces in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 4.13.1, `KostantSection.dimension` sums the dimensions of the spaces of sections of the weighted powers of the twisting line bundle, with their Kostant multiplicities. If the degree $d$ of the twist is nonnegative and exceeds $2g-2$, `dimension_eq` proves

$$
2\dim = |\Phi|d+2r(1-g+d).
$$

Here $g$ is the curve genus, $r$ is the rank of the character lattice and $\Phi$ is the root index set of the split pinning. The curve is smooth, proper, geometrically connected and of relative dimension one over a field. The pinning satisfies `GoodCharacteristic`.

## Counting the exponents

`rank_sum` uses Chevalley restriction and the Kostant coordinates theorem to sum the multiplicities. `exponent_sum` relates the multiplicities to `Kostant.centralizer_basis`. The degrees of that homogeneous basis sum to half the root count. A basis vector of degree outside `KostantDegree` would belong to a zero principal grade by the root height bound. Within each degree the corresponding basis vectors remain linearly independent in the graded centralizer. Their number is therefore bounded by `kostantRank`. Summing gives equality since the basis has size $r$, so all the individual bounds are equalities. Summation by degree gives the exponent identity for the actual Kostant multiplicities.

## From powers to the dimension gap

Each weight is the principal degree plus one. By positivity of the weights and nonnegativity of $d$, the tensor powers still lie in the range of `Curve.h_zero_eq`. `coefficient_dimension` computes the section count for each power. Summing and using the two multiplicity identities gives the displayed formula. `subsystem_gap` compares two such counts of equal rank when the smaller root set is identified with a proper subset stable under negation. It applies `LeviImage.root_gap` and `LeviImage.dimension_gap` to get a difference at least $d$, as in Corollary 6.3.6. The identification of a section scheme with an affine space having this many coordinates and the extension to nonsplit coefficient bundles require further arguments.
