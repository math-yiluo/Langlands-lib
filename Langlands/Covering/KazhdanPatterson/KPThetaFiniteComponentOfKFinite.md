# Finite-place isotypy from archimedean compact-finite sections

`kpThetaFiniteComponent_of_kFinite` proves `KPThetaFiniteComponentOfKFinite`,
the implication from `KPThetaFiniteComponentKFiniteStatement` to
`KPThetaFiniteComponentStatement`. This is a reduction for the finite part of
[Kazhdan and Patterson, *Metaplectic forms*, Theorem II.2.1, p. 118](https://www.numdam.org/item/PMIHES_1984__59__35_0/).
The implication uses the compact-finite assertion as a hypothesis. It retains
the original smooth assertion's quantifiers over the continuation and the
residue map.

For at most one diagonal coordinate, the small-rank global kernel and
continuation, together with the local factorization and nonvanishing of the
long operator, give single-place isotypy directly as in
`KPThetaFiniteFactorizationSmallRank`.

Otherwise, restrict the given Eisenstein identities, meromorphy and residue
limits to the compact-finite submodule and apply the hypothesis. The local
long-intertwiner image is irreducible by
`isIrreducible_kpFinitePlaceLocalImage_of_pos` and admissible by inclusion
in the target principal series. The embedding into the adelic cover is the
inverse local cover equivalence followed by the continuous inclusion at the
chosen place. It projects trivially at infinity. Every element over the
compact group at infinity belongs to the local commutant by
`mem_localCommutant_of_eq_ofInfinite`. Thus the hypotheses of
`residue_isotypic_of_archimedeanFinite` hold, and that lemma gives isotypy
on the full smooth residue span for the same local image and embedding.
