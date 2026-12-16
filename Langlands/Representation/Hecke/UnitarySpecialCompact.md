# A special vertex and support escape in a realized unitary plane

The argument in `Langlands.Hecke.UnitaryCongruence` identifies a special compact subgroup by its root elements. This gives the geometric comparison needed for the [ramified example](../../../notes/renard/v53-subalgebra-finiteness-counterexample.md) without calculating the metric on an explicit tree.

## The integral compact

For a building datum $D$, `HasRootVertex D a` asks for each nonidentity point of the root group of $a$ to belong to a special vertex compact together with both members of an opposite factor pair. The vertex can depend on the point. `integral_special` assumes the group axioms of $D$, this vertex property and a [rank-one chamber](UnitaryRankOne.md) realized by a plane over a proper ultrametric field.

Use the upper unipotent $u$ of parameter $i$. The matrix at the upper right proves $u\ne 1$, and the root comparison puts $u$ in the prescribed root group. Write $v,w$ for its opposite factors at the resulting special vertex. By `IsOppositeFactorPair.weylAction_eq_neg`, the normalizer element $m=vuw$ sends $a$ to $-a$. Its inverse does too, so the root conjugation lemma puts $m^{-1}um$ in the negative root group. Applying the comparison to the reverse chamber identifies that group with the lower unipotent group. The [opposite-factor calculation](UnitaryPlane.md) now gives a lower parameter of norm one for $v$. By `availableCompactCore` the vertex compact is maximal among compact subgroups. `Plane.Realized.eq_integral` therefore identifies it with the integral compact in the given coordinates.

## From the level subgroup to the Hecke obstruction

`Escaping` requires a chamber-compatible transversal $T_0$ containing one for the given centralizer datum. With $C$ the ambient image of the dominant part of the split uniformizer subgroup and $S$ the ambient image of their products with $T_0$, the condition is that for every compact $T$ there are $p,q\in S$ and $k\in K$ with $pkq\notin K C T$. Here $K$ is the level of the plane.

`refute` assumes the root vertex property for the building data with the indicated root pair, the split diagonal bounds on the positive cone, and escape for every centralizer datum of the torus. It starts from `bruhatTitsAvailability` and uses `validAssignmentTorusRebasing` to choose a valid assignment with exactly the prescribed torus and inclusion. The group axioms and the comparison above identify a special compact containing $K$. Normality follows from `Plane.conj_mem`, and `Chamber.basis` supplies the decompositions, contraction and cofinality for every standard face. The matrix embedding gives the Hausdorff property, and local compactness of rational points provides a Haar measure for the Borel space. Applying [the support obstruction and its consequences](RenardIwahoriHeckeEscapeProof.md) with this same assignment, vertex, level, transversal and measure gives the negation of the unrestricted finiteness assertion.
