# Positive ordinary values on the full Levi interval

In the paired splitting argument the local factor left after removing the auxiliary places is an ordinary value at each admitted root subsystem. The given stable Lie family only supplies the row at the top of the original Levi interval. `StableLieFamily.positiveTable` extends this row using normalized local models at the other admitted nodes.

## Construction

Assume the original induced families are normalized and that the characteristic divides neither the Weyl group order nor the order of the finite group acting on the datum. Given invariant Levi directions, use the resulting chamber and `RootInduction.nodeModel_nonempty` to choose models on the proper Levis. At the top use precisely the supplied induced data, local Levis and families. For each such model, `RootInduction.NodeModel.positiveOrdinary` uses the restricted parameter and weights each rational class by the stabilizer measure of its positive subgroup, as in `PositiveFaceMass`.

Set the value to zero on unused nodes. In an invariant frame the admitting Levi of any used node is unique by `InvariantCut.admits_unique`. Thus `positiveTable_at` evaluates the table using the given admission, and `positiveTable_top` recovers the specified `positiveRow`.

## Compatibility on faces

Assume `LocalFaceModelStatement` for the field and unramified quotient. The construction `InducedBlocks.ClassModel.matchOfPositiveModel` uses `embeddingOfModel` to realize the face and identify its Levi and character restrictions. The coefficient transport in `matchOfPositive` then uses the intrinsic description of the positive subgroup by convergence of successive powers.

To compare two node models, put each positive block in both entries of `InducedBlocks`, of which only the retained entry is used. Apply `ClassModel.Match.value` and evaluate the uppermost face of the smaller model by `leviBlock_value_top`. This gives `positiveOrdinary_face`. The induced face is itself admitted at the lifted cut, so `positiveTable_face` identifies its table entry with the original block evaluated on that face. The argument concerns one side of the pair at a time and imposes no matching hypothesis between the two stable families.
