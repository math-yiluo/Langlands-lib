# Multiplicity freeness and the auxiliary principal series commutant

For theta-stable data in the sense of `VoganCharacterData.HasThetaStableData`, let $I$ denote `imaginarySeries` of `VoganUnitaryCoverage`. This is normalized induction in the theta-stable Levi from the character $\delta$ of the minimal zero Levi, with the split parameter replaced by its imaginary projection. Let $B$ be `singularSplitGroup` of `CayleyFineCount`. Then
\[
  \dim_{\mathbb C}\operatorname{End}^{\mathrm{bdd}}_{L}(I)\le |B|.
\]
Here $L$ is the theta-stable Levi. The bound uses the whole group $B$ defined from $\delta$ and the chosen minimal pair, without requiring that its elements fix the imaginary projection. It concerns the auxiliary representation $I$.

## Derivation

`IsMultiplicityFreeSumOf` requires a finite orthogonal Hilbert sum of irreducibles in which equivalent summands have equal indices. For a unitary representation with such a sum, `finrank_commutant` gives equality of the commutant dimension and the index cardinality. The projections give the lower bound by `card_le_finrank_commutant`. For the upper bound apply `commutant_bound` of `OrthogonalSumCommutant` to the diagonal set of pairs.

By `imaginarySeries_decomposition` choose a finite orthogonal decomposition of $I$. For any such decomposition, `pairModuleSum` passes to a direct sum of the canonical Harish-Chandra pair modules. The finite sum of the included ranges is the whole space by surjectivity of the given sum map, so `isPairModuleDirectSum_of_orthogonal` applies.

By `exists_fine_of_imaginarySeries` of `VoganFineCoverage` each summand contains a fine compact type. Its occurrence in the total gives an inducing eigenvector by `CharacterEvaluation.exists_eigenvector`, normalized so that evaluation on its image is one. Thus the type is a fine label. The evaluation of any compact intertwiner on this same vector determines the intertwiner, by `intertwiner_eq_zero` from `VoganInducingMultiplicity`. Consequently the label occurs with multiplicity one in the total.

`unique_piece` places the label in just its chosen summand. If another summand were equivalent, the bounded Hilbert space equivalence would transport the occurrence to it. This proves multiplicity freeness. Likewise equivalent selected labels must belong to the same summand. Apply `card_le_singularSplitGroup` to the selected labels for the length bound in `imaginarySeries_count`, then use the commutant equality to obtain `imaginarySeries_commutant_le`.
