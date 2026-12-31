# Classical block changes and auxiliary regularity

`Langlands.Stabilization.Global.simpleClassical` proves the [signed chart
criterion](SimpleClassical.md) from [`SimpleOrbitStatement`](SimpleOrbit.md)
and [`SimpleRationalStatement`](SimpleRational.md). For each elliptic
coordinate $e$ of the local family $Z$ satisfying the indicated chart
hypotheses, the conclusion is `Z.SimpleGeometry e` on the auxiliary regular
loci.

Compose the identification of the top base group with an injective
homomorphism $j$ into the group in which the conjugations take place. If the
endpoints of every elementary change become conjugate via $j$, then the same
holds for the generated equivalence relation by reflexivity, symmetry and
transitivity of conjugacy. This proves the two rational conjugacy
requirements, for repeated charts and for pair symmetries. The given
unweighted identity symmetry represents $1$. The remaining conditions on the
twist, central character, regularity of the projections, relevance and
symmetry weights come directly from `SimpleClassical.Charts`. Once the top
symmetries give coverage, these data yield `RationalGeometry` for the
composite homomorphism. Apply the second part of `SimpleRationalStatement` to
obtain `SimpleGeometry`.

For split symplectic, split odd special orthogonal and unitary groups, use the
identity for $j$, giving coverage by surjectivity. The conjugacy of a single
change follows from the block formula of `SimpleOrbitStatement`, using its
simultaneous choice of charts in the unitary case.

For even special orthogonal groups $j$ includes the matrix group $\mathrm{SO}$
into the full isometry group. For a block change use a root of the
discriminant parameter in an algebraic closure to apply the orthogonal orbit
formula for either residual sign. The wing formula allows independent choices
of roots for the two flags. Both formulas give an isometry over the base
field, and the equality of matrices yields conjugacy in the full group.

For coverage,
[`Even.epsilon`](../../Endoscopy/Classical/TitsEvenEpsilonProof.md) gives an
involution $\varepsilon$ outside $\mathrm{SO}$ with the specified reflection
matrix. The intertwining equation in `SimpleClassical.Reflection` shows that
the given unweighted top symmetry acts by conjugation by $\varepsilon$. Since
the identification is surjective, `Subgroup.inclusion_range` identifies the
image of the composite with `Even.special`. If $g$ lies outside this image
then so does $g^{-1}$. Apply
[`Even.reflection`](../../Endoscopy/Classical/TitsEvenFullTopology.md) to
obtain $\varepsilon g^{-1}\in\mathrm{SO}$ by the determinant calculation for
two isometries of determinant $-1$. Taking inverses gives
$g\varepsilon^{-1}\in\mathrm{SO}$, exactly the right coset condition in the
first part of `SimpleRationalStatement`.
