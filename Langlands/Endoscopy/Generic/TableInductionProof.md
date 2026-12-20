# Proof of genericity by induction at table keys

`Langlands.Endoscopy.Generic.tableInduction` proves
`TableInductionStatement`. It is `tableInduction_of_inputs` applied to
`classicalComparison` (module `ClassicalComparisonProof`), to
`tableComparison` (module `TableComparisonProof`) and to
`classicalInduction` (module `ClassicalInductionProof`), all in
`Langlands.Endoscopy.Generic`.

`ProductECR.tensorRelation` first turns a proposed list of pairs of
connected tests into a sum of Schwartz–Bruhat tensors on the full product.
At each point of its support some term is nonzero, so both coordinates
belong to the respective identity components. Its function is precisely
the sum in `MatchesSum`. Apply the distributional identity once to this
sum. Linearity and `Distribution.tensor_apply_tensor` compute the value
as a sum of products of the two stable values. Evaluation of the normalized
sums on connected tests agrees term by term with `Spectrum.connectedValue`.
This argument allows the empty sum. For size one, taking a constant family
on `Fin 1` gives the literal `ECR2Statement` branch of `TensorRelation`.

`tableInduction_of_inputs` uses the family of connected packets obtained by transporting
the specified packets along equalities of parameters. The two twist laws
of the catalog follow from `PacketTable.twist_dim` and `twist_arthur`.
The last clause in `Presents` converts the two temperedness conditions in
both directions. The singleton data therefore give precisely the singleton
case of `ClassicalInductionStatement`.

In the other case `ClassicalComparisonStatement` gives the external product
data. Use `TableComparisonStatement` to realize the regular comparison.
Transport of a packet commutes with evaluation at its base datum by equality
induction. Applying this on each side identifies the full endoscopic datum
with `B.endoscopic` of the chosen split. Hence the tensor identity above
applies to the correct packets and embedding. Both transported connected
packets belong to the family by the two key membership hypotheses.
`ClassicalInductionStatement` now applies, and taking the reflexive
parameter equality returns the result at the original key.
