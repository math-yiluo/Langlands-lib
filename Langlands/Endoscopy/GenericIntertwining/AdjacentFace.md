# Integral directions along an adjacent face

`AdjacentFaceStatement` is an auxiliary geometric implication for the common-Levi calculation in AGIKMS v3, Proposition 1.7.2 and §A.6. The formulation with integral directions comes from comparing the exponents of the scalar normalizing factors with the gradings of matrix entries in `ClassicalWeightData`.

Fix an integral split center for a dual Levi and a matrix frame for the group. For each parabolic with the prescribed Levi, the matrix cone consists of those cocharacters for which the row grade is at least the column grade at every nonzero entry of every matrix in the parabolic. `ArthurNormalization.ChamberCones` requires that these cones cover the split center and that each cone be given there by the weak inequalities for all its dual nilradical weights.

Assume these cone conditions, `ChamberDistance` for the separating-Levi distance and the product identity `WeightPartition`. Then `ArthurNormalization.AdjacentFaces` holds. More explicitly, let \(T\) be the unique Levi separating \(P,Q\). There is an integral form \(r\) such that every split central direction \(x\) with \(r\cdot x=0\) has both properties below.

* All dual Levi weights for the two intersections with \(T\) vanish on \(x\).
* There is an integral split central \(z\) for which both \(z+x\) and \(z-x\) belong to both matrix cones.

The second property allows one to use a common grading that separates entries with different \(x\)-grades. The choice of \(z\) can depend on \(x\). The form can be zero, in particular when both sets of Levi weights are empty. The statement is conditional and does not assert the cone hypotheses for particular matrix models.
