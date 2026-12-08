# Harris signature charts on a small presentation

`HarrisSmallUnitaryData.realEmbeddingEquiv` matches the real embeddings of the
small totally real field with those of the given field by precomposition with
the inverse field isomorphism. The transported section `cmSection` composes
the chosen complex embedding at each corresponding place with the isomorphism
of CM fields. The commuting field square gives `isCMSection_cmSection`.

At corresponding places, `realTensorEquiv` identifies the real scalar extensions.
It uses `Langlands.Brauer.tensorSemilinearEquiv` to tensor the algebra equivalence
with the identity on the reals, sending `x ⊗ a` to `x ⊗ e(a)`. This ring equivalence
preserves the real algebra map because its action on the first factor is the
identity. The scalar-extended involutions commute with the map on pure tensors
by the involution comparison and on arbitrary tensors by additivity.

`charts` composes that comparison with each given `HarrisSignatureCharts.equiv`.
It pulls back the distinguished place and retains the signature at every matched
place. The chart's center formula follows from the commuting map from the CM
field to the algebra. Consequently `charts_component` compares the evaluations
of the original algebra elements in the two charts.
