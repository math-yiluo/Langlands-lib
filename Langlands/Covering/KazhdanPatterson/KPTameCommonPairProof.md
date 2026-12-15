# Detecting the shared tame model

`kpTameCommonPair` proves `KPTameCommonPairStatement`.

The first standard scalar is the trace multiplied by a nonzero square root, the last standard scalar is the determinant, and the degree-zero scalar is constant. Thus equality of trace and determinant is equivalent to equality of the two tame parameters by `eq_of_standardHeckeScalar_eq`.

For the uniformizer in these parameters the proof adapts the construction of `KPStandardCosetGeneration`. The standard diagonal double cosets lie in the stated algebra, as does the inverse of the last one by centrality and the normalizer product formula. Apply `sphericalHeckeGeneration` and cancel the auxiliary power of the last double coset one factor at a time. Transport from canonical topological data to the data of the characteristic-zero local field. This retains the particular uniformizer used for the pairs.

Choose a tame trace model of the first subspace. Its fixed space is a line by nonvanishing and the dimension assertion of `exists_tameTraceModel`. The coprimality condition reduces to coprimality with one. Apply `tameParameter_eq_iff` to the chosen model on each subspace. Equal parameters make this model common. Conversely, for any common model, the two homeomorphism conditions identify the split topologies, so admissibility holds for the tame topology. The common model and the chosen one are equivalent by `IsKPL2RightTranslationIsotypic.nonempty_equiv` on the first subspace. Transport isotypy on the second subspace along this equivalence and use the parameter criterion again.
