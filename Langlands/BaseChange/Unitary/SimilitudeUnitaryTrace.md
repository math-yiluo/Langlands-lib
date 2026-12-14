# Unitarizable models for local traces

`UnitaryTraceModel` records the local representation and operator needed for the finite character expansion in `SimilitudeSpectrumSpan`. It consists of a complex admissible unitarizable representation, finitely generated over the group algebra, with an intertwining map into its twist by an automorphism. The twisted trace uses that intertwining map even when it is singular.

This is an internal consequence of `admissibleUnitarySemisimplicity` and `twistedDistribution_mem_of_semisimple`. The former applies because compact open subgroups are cofinal in the locally profinite group. The resulting semisimple module is Noetherian by finite generation. The latter theorem then shows that the model's trace belongs to any subspace containing the traces of twisting isomorphisms on irreducible admissible representations.

For the lower similitude group the automorphism is the identity. Schur's lemma makes each such isomorphism scalar, giving `unitaryTrace_mem_ordinarySpan`. On the upper group `exists_similitudeCyclicTerm` gives the scalar multiple of a normalized twisted character needed for `unitaryTrace_mem_cyclicSpan`. Together these inclusions allow `exists_normalized_spectrum` to apply to the two model distributions.
