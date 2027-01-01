# Positive principal levels and chambers on a GL cut

`PacketTable.GLComparison.cutRay` proves `CutRayStatement` by applying the
block chamber theorem to the coordinates of a reflection-stable cut.

The isomorphism `P.e` followed by the block diagonal map is a closed embedding
onto the block Levi. The inverse Levi half modulus is trivial on the preimage
of an open kernel, and the block scalar pulls back to a central element since
it commutes with every block. Thus `PrincipalCuts.eventually_deep` gives the
deep lift data for all sufficiently large depths and compactness of the Levi
level. The embedding also supplies the nonarchimedean group structure.

In the target coordinates the Levi and upper radical are the specified
matrix groups. Reflection stability gives stability of the upper radical.
The hypotheses on the opposite radical and the positive principal levels
then allow `PrincipalCuts.blockLevels_of_equiv` to transport the factorization.

The powers of the central element are fixed in ambient coordinates by the
twist and correspond to powers of the given scalar. The strict inequalities
on block valuations give the ratio limits. For a point where the test is
nonzero, left invariance at the deep level keeps the test nonzero throughout
the corresponding coset. Hence any compact set containing the nonzero locus
meets the covering condition of `Descent.blockChamber`. This gives `OnRay`
and the right invariance and radical Jacobian throughout each sufficiently
deep translate of that set.
