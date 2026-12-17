# Finite translations of the joint ordinary test

`kpJointLinearWeights` extends the ordinary local weights by the constant one at infinity. The degree-one unit condition in `kpJointFiniteData` makes this family one on the tame levels away from finitely many places. Indeed, almost all levels are integral and the determinant of an integral invertible matrix is a unit.

`kpJointFullLinearTest.tensor` factors the full test into the restricted product of these extended weights and the joint archimedean function. In the restricted product coordinates, restricting the product to the image of the finite places leaves its value unchanged. `kpJointLinearWeights.word` proves by induction that extension commutes with inserting an ordered list of standard letters. At each step the update occurs at the finite place of that letter.

`kpJointFiniteData.linear_word` identifies the resulting full test with `kpTraceInsertWord` on the ordinary adelic group. This is a specialization of `kpTraceInsertWordAt.linear` to the extended weights. By `kpTraceLinearCoordinate.single`, each translating element has identity component at every infinite place. Therefore `kpTraceInsertWord.mul_invariant` carries the entire joint archimedean factor through the ordered integrations, with no product assumption on that factor.
