# Uniform Jacquet counts for metaplectic tensor induction

Module `Langlands.Covering.KazhdanPatterson.KPTensorUniformJacquetCount`.

`KPRefinementCuspidalRange` says that a representation of a covered Levi
embeds in normalized relative induction of a quasicuspidal representation
of a refining covered Levi. `KPRefinementCuspidalRange.of_tensor` takes a
metaplectic tensor of irreducible coarse factors. It assumes that their
Jacquet modules at the inner shapes are metaplectic tensors of the prescribed
quasicuspidal fine factors. The coarse shape, the inner shapes, and the
flattened shape have positive block counts, and all their block comparison
cochains are identically one.
`exists_refinedCoveredInduction_tensor_embedding` gives the relative induction
embedding, and quasicuspidality of the fine factors gives quasicuspidality of
the fine tensor.

`KPRefinementCuspidalRange.repLength_uniformJacquet_induction` assumes
this embedding, uniform fine block sizes, and irreducibility of the
relative Jacquet module. It computes the length of the normalized
Jacquet module along the fine shape of the whole-group induction. The
proof transports the embedding and both whole-group functors to the
matching root subsets and applies
`kpLeviJacquet_induction_uniform_length`. Composition length is unchanged
under the pullbacks because a surjective group homomorphism gives an
order isomorphism of the two lattices of subrepresentations.

The relative tensor and induction comparison uses Kaplan, Lapid and Zou,
Proposition 5.1 and Proposition 5.2(6). The count uses the geometric lemma
in Proposition 5.7.
[Kaplan, Lapid and Zou](https://doi.org/10.1090/ert/659)
