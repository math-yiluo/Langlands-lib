# The full central character of a discrete summand

`KPDiscreteCentralCharacter hν V` consists of a continuous complex character
of the centre of the adelic extension, its scalar action on every vector of
$V$ by `kpL2RightAction`, and its triviality on the intersection of the
centre with `kpAutomorphicSubgroup D σ`. Here $V$ is a submodule in the
$L^2$ space of `KPAdelicDiscreteSpectrum` with right invariant measure $ν$.
The definition is the analogue of `Langlands.Global.CanonicalL2CentralCharacter`
for the adelic cover. It separates the action of the whole centre from the
coefficient character in the definition of a genuine discrete subspace.

## Existence

`nonempty_kpDiscreteCentralCharacter` applies to every genuine discrete
subspace in positive rank over a number field with a finite right invariant
measure. The coefficient group is finite and killed by the degree $n$.
The rational lift projects to the rational embedding. The local extensions
are topological groups, their projections are local homeomorphisms, and the
lifted levels are open at almost every place.

* `kpL2RightAction_central_trivial` moves a central element of the
  automorphic subgroup to the left of each coset representative. This fixes
  the quotient point and hence every $L^2$ vector.
* `continuous_kpL2RightAction_orbit` uses `kpSplitCentreAutomorphicHomeomorph`
  to identify the quotient with the quotient by a discrete subgroup of
  the group modulo lifted positive scalars. This gives a second countable,
  locally compact Hausdorff space. Joint continuity of right translation
  follows by descent along the open quotient map. Continuity of pullback
  on $L^2$ follows by `Continuous.compMeasurePreservingLp`.
* Restrict the isometries to the closed irreducible subspace. Their adjoints
  are the operators for the inverse elements. By
  `exists_eq_scalar_of_commute_of_star_mem`, every central operator is a
  scalar there. Evaluation on one nonzero vector determines the scalar
  uniquely, and `exists_character_of_forall_eigen` assembles these values
  into a character. The matrix coefficient at that vector divided by its
  squared norm proves continuity. The first step gives triviality on the
  central elements of the automorphic subgroup.

## Local comparison

`kpL2RightAction_scalar_eq_of_isotypic` assumes the two subspaces are
isotypic along a homomorphism for one irreducible representation. If a
particular element of the image acts by a scalar on each subspace, then
the scalars agree. A nonzero intertwiner into the first subspace is
injective by irreducibility. Thus the first scalar already describes the
action on the common representation. A nonzero intertwiner into the second
subspace transfers that action to a nonzero vector there. This comparison
only uses the occurrence part of the isotypicity hypotheses.
