# Proper presentations at the component tempered stage

This is a conditional reduction for Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
§§1.5–1.6, 1.10 and Appendix D (Theorem D.2.1 and Remark D.2.2).
The starting point is the [proper tempered step](InducedStageStatement.md).
Here the induction hypothesis is `(L.componentClaims C).Below G`, so a
residual orthogonal plane is tested by unitarizability.

## Input at the distinguished presentation

`InducedLabels.ComponentInductionInput` assumes a proper presentation with
at most one inserted pair of good type, disjointness, assignment of the
induced labels and a principal comparison with the full induction traces.
The analytic input is `ProperInduction.PreservesComponent`. The geometric
bound says that an abelian identity subgroup of index two at the target
forces degree at most two.

For central translation, one alternative assumes every inserted block has
other type and conjugate duality preserves dimension. In this case there
is no missing representative. In even orthogonal type the good dimension
is even since the total degree is even and the remaining dimensions occur
in pairs. This gives the required determinant identity. The other alternative
uses the central exchange statement on a parameter with no bad blocks,
with semisimplicity and the ordered exchange data.

## Proof

`principal_iff_of_split` identifies the principal comparison with ECR1
using the vanishing Arthur representative. Reindex the sum by the pairs
of residual occurrences and marked summands. In each actual induction,
`Summands.trace_scalar` with the identity operator gives the ordinary
trace as the sum of the traces of the indicated labels.

`componentInducedStage` obtains multiplicity freeness of the residual
packet from strict descent. With the central calculation and supported
identities at words with trivial permutation, `SinglePairStatement` gives
pairedness, multiplicity freeness, realization of the chosen counts, ECR2
and the intertwining relation for every presentation. The realized
induction gives the ordinary coefficient bounds by `LocalSystem.proper_tempered`.
The Levi boundary and the geometric bound exclude an abelian identity
subgroup of index two at the target, giving component temperedness as well.

`WordSupport` specifies the implication needed from a comparison on a
single word. The row predicate may be `TablePlace.SignedRows` or
`TablePlace.CommonRows`. `componentStageOfRows` supplies the restricted
comparison at the current degree, pairedness and multiplicity freeness
at the residual key, and ECR2 for tempered parameters on the required
smaller group. The row construction and the word implication are inputs.
