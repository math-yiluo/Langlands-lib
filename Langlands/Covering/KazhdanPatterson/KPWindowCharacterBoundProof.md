# Uniform character bound on the determinant window

`kpWindowCharacterBound` proves `KPWindowCharacterBoundStatement`. The proof uses the assumed local character values and compact discriminant bounds for a genuine irreducible representation square integrable modulo the center. The argument works throughout the regular semisimple locus, so in particular on the determinant window.

Choose a uniformizer. For each block shape, `Jacquet.exists_power_slope_reduction` gives a compact set of representatives modulo conjugation and positive block scalar powers of degree `n`. Apply `kpChamberCharacterBound` for each of these compact sets. The sum of the resulting nonnegative bounds over the finitely many block shapes is a uniform bound.

Indeed, for a regular element of the cover, lift the conjugating matrix from the slope reduction and denote the conjugate by `u`. Its projection is the product of a positive block power and the embedded compact representative. Take `z` to be the chosen central power lift of the block scalar in the covered Levi. Then `z⁻¹ u` projects to the representative, belongs to the covered Levi and translates back to `u` exactly. Thus the bound for this shape applies at `u`. Uniqueness and conjugation of local character values identify the original character value with that at `u`, and `weylDiscriminant_conj` gives the same invariance for the weight.
