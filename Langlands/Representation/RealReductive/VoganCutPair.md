# Pairs for Cartan gradings

For a cut with nonnegative weights $B$ and positive weights $N$, `VoganCartan.Cut.pair` combines the Lie subalgebra for $B$ with the compact Cartan subgroup $T$. Its designated compact Lie algebra consists of the Cartan vectors in the complexified compact Lie algebra. Tangency of a curve in $T$ requires a Cartan velocity and the tangent relation of the ambient group. Every real compact Cartan direction occurs, by the corresponding one-parameter subgroup. The adjoint action preserves the sum of the weight spaces for $B$ and fixes the complex Cartan pointwise.

The map `ambient` includes both the group and the Lie algebra in the ambient pair. For nested sets of nonnegative weights the inclusion of the smaller pair is geometric and composes with the larger ambient map to give the smaller one. The two pairs have the same tangent data because zero is in both cuts.

The internal lemma `hyperplane` applies when the larger set adds just one root, and a weight denominator has a nonzero vector in that root space. Independence of the root spaces gives uniqueness of the complementary coordinate. Root multiplicity one makes every vector a sum of a vector from the smaller cut and a scalar multiple of the denominator vector. Together with the tangent calculation these give the hyperplane conditions used in the change of polarization.
