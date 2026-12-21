# Recovering perverse constituents from traces

This module gives a criterion for the last sentence of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.8.8. It isolates the conditions on simple perverse sheaves needed to recover each perverse degree from the trace functions of a complex.

## Additivity along truncations

Let $t$ be a t-structure and $\chi$ an isomorphism-invariant function into an abelian group, additive on distinguished triangles. The contractible triangle at zero gives $\chi(0)=0$. The triangle cutting the truncation $\tau_{\le b}K$ at $b-1$ gives the recurrence

$$
 \chi(\tau_{\le b}K)=\chi(\tau_{\le b-1}K)+\chi(\tau_{\ge b}\tau_{\le b}K).
$$

If $K$ is bounded below by $a$, the first truncation vanishes whenever its upper bound is below $a$. Iterating the recurrence proves `sum_of_pieces` for any interval $[a,b]$ bounding $K$.

For a separated finite type scheme $X$ over a finite field and an invertible coefficient prime, `traceFamily` collects the [arithmetic trace functions](PerverseTrace.md) for every positive extension degree and every point in that degree. This is additive on triangles by the pointwise identity. A shift by $i$ multiplies it by $(-1)^i$ by compatibility of Weil realization with shift and `WeilComplex.traceFunction_shift` in `WeilConjectures`. Applying the recurrence to the middle t-structure gives `traceFamily_perverse`, the alternating sum of the trace families of the perverse cohomology objects.

## Detection criterion

Let $P_i$ be a predicate on the simple constituents allowed in degree $i$ on both sides. The sets of isomorphism classes they determine (`simpleClasses`) must be disjoint for distinct degrees. Assume integer linear independence on their union for `classTrace`, which takes the trace family of a representative of a perverse isomorphism class.

For any specified degree choose a common bounding interval containing it, by boundedness of the middle t-structure. The alternating sums over this interval agree when the original trace families agree. Every short exact sequence in the heart gives a distinguished triangle, so the trace family is an additive invariant of this abelian length category. `common_perverse_of_trace_eq` applies [graded multiplicity recovery](../Counting/GradedMultiplicity.md) on the interval and selects the specified degree. The conclusion gives an actual common semisimplification in each perverse degree. Establishing disjointness and independence in a geometric application remains separate.
