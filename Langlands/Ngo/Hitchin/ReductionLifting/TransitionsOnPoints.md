# Transition data on refinements

A `Transition` packages a natural assignment on pairs of points with the same base point. It is represented by the value on the two projections. The condition `Law` is the cocycle identity, with the transition taking the second frame to the first. A transition pulls back along any map taking pairs over one point to pairs over one point.

A `Problem` specifies a preliminary transition which satisfies the identity after applying the group homomorphism and on all tests where the parameter ideal vanishes. A solution on a refinement satisfies the full cocycle law and agrees with both prescriptions. Inversion preserves the prescriptions when the two points are exchanged, by the two given cocycle laws. For a refinement over an affine subobject whose map to that subobject is faithfully flat, `Problem.affine` applies `Cover.correct` on the subobject. Monicity ensures that the same pairs of points occur there and over the ambient space.
