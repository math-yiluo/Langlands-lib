# Operator comparison for absorption of a split plane

Consider a presentation $q$ retaining a `PlanePair` with label $b$ and a presentation $p$ with residual group split even of degree zero and GL multiset $q.\mathrm{glList}+\{b\}$. This is the exceptional change of presentation from `PlaneAbsorption`. The comparison here is an internal reduction to two flip identities on an occurrence resolution $E$ from $q$ to $p$.

* `PlaneOperators.old` asks that each flip of $q$ intertwine through $E$ with each flip of $p$ carrying the same label.
* `PlaneOperators.extra` asks that a flip at label $b$ on the target act on each forward map's image by the residual sign of the source occurrence for each single residual slot. This condition is vacuous if there are no slots.

`PlanePair.classes` follows by writing a representative as a sum of coordinate vectors. All slot labels equal $b$, so their images in the component quotient coincide. The sum of coefficients in $\mathbf F_2$ is either zero or one. This gives zero or a single generator, including the empty case where only zero occurs.

Assume `StandardRange`, the action laws on both presentations and `BlockSwaps` on the source. `PlaneOperators.generators` matches permutations to the unit, old flips by the first identity, and nonzero residual classes by the second identity. In the last case the standard sign comparison makes the new label good, so the inserted generator has the same ambient class as the retained one. `TraceLift.of_generators` then gives the forward lift of words preserving classes and traces.

`PlaneOperators.lifts` also supposes `BlockSwaps` on the target and trivial action there of flips at bad labels. Dimension zero leaves no residual slots there. Hence the target satisfies `ReflectionScalars` and its operators descend to component classes. The general lemma `TraceLift.reverse` chooses a source word over any target class and applies `TraceLift.compare` using target descent. This gives the reverse trace lift without a second resolution. The result assumes the resolution and the indicated operator identities.
