# Normalized measures in a model tower

`RationalLie.modelTowerStatement` proves
[`ModelTowerStatement`](ModelTower.md). Fix a torus $T$ over a
nonarchimedean local field $F$ and a stable tower of integral models with
centralizer embeddings from $T$. The key step is to express transport of
one measure on $T(F)$ by a volume condition inside each rational stabilizer.

## From the centralizer to the stabilizer

At a node with ambient group $G$, write $H_c=G(F)_{x_c}$ for the stabilizer
of the supplied Lie element $x_c$ and $j_c:T\to G$ for its centralizer
embedding. `ModelNode.realized` applies
[`stabilizerStatement`](RationalLieStabilizer.md) to get a topological
group isomorphism $f_c:T(F)\to H_c$ whose composite with the inclusion
$H_c\hookrightarrow G(F)$ is $j_c(F)$. Injectivity of this inclusion
forces any two such maps to agree on every point, hence the whole family
is unique.

The group $G(F)$ is Hausdorff in the rational point topology. Its
[model Haar measure](RationalLie.md), normalized to give the integral
subgroup mass one, is regular by `Measure.regular_haarMeasure`. Since $G$
is connected reductive, its rational points have
[trivial modular character](../../BruhatTits/MaximalProP/AvailableChamberMaximality.md).
Thus the same measure is right invariant.

## The volume condition

Put $P=T(F)_{0+}$ and fix a [reduction Haar measure](ReductionHaar.md)
$dt$ on $T(F)$. Its mass on $P$ is $q^{-d/2}$, where $q$ is the residue
cardinality and $d$ is the dimension of the inertia invariants in the
rational character space. For any realization of the node,
`ModelNode.induced_iff_normalized` uses the equality of sets in $H_c$
$$
  \{h\in H_c\mid f_c^{-1}(h)\in P\}
  = \{h\in H_c\mid h\text{ has ambient image in }j_c(F)(P)\}.
$$
Indeed, on the left $f_c^{-1}(h)$ witnesses membership on the right.
Conversely, if $z\in P$ maps to the ambient image of $h$, then $f_c(z)=h$
by injectivity of the inclusion. Applying $f_c^{-1}$ gives the claim.

By [`torusLieMeasure`](TorusLieMeasureProof.md), the stabilizer measures
are the pushforwards $(f_c)_*dt$ exactly when each gives the set on the
left mass $q^{-d/2}$. The right side therefore gives precisely the test
in `ModelNode.Normalized`. The same theorem gives a unique induced choice
of [measures](StableMeasure.md), including the compatible measures on
$H_c\backslash G(F)$. `ModelNode.unique_normalized` transfers this existence
and uniqueness through the equivalence of the two conditions.

## The stable recursion

Choose one $dt$ by `reductionHaar` and use it at every node. The unique
normalized choices at the nodes form a family, and two such families are
equal by pointwise uniqueness. For any realization and any reduction Haar
measure, [`TorusLieTower.Evaluates`](PairedStableNormalization.md) asks
for a family induced from that measure whose stable values form the given
vector. Replacing the induction condition at each node by its volume test
leaves the same family and the same `LieSumData.stableValue` equations.
This gives both directions of the characterization. The representatives,
vertices and subtraction rule are inputs throughout.
