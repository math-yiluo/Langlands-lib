# Identity, composition and factorization of the genuine lift

`ReductionCompositionStatement` expresses the factorization in T. Kaletha,
*On L-embeddings and double covers of tori over local fields*, Amer. J.
Math. **148** (2026), Constructions 5.1.5 and 5.4.3, Lemma 5.4.4 and
Proposition 5.5.1 for (5.5.1), pp. 1259–1260, 1266–1267 and 1274
(`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).
It includes the identity and composition laws derived from those formulas.

For $f:S\to T$ and a datum $E$ on $T$ with signed set $A$,
`E.pullLabels f` is the intermediate datum $M$ on $S$. It keeps $A$ with
its action and negation, replacing the label at $a$ by the composite of
$f_K$ with the old label. Galois compatibility follows by naturality of
precomposition. For a reduction $π:R\to A$ from $D$ to $E$ over $f$, the
label condition becomes exactly the condition for $π$ from $D$ to $M$
over $1_S$. The identity of $A$ gives the reduction from $M$ to $E$ over
$f$. This gives the following assertions about `IsReductionLift`.

* The identity reduction on a datum lifts to the identity map. A reduction
  over the identity of the torus gives a continuous group isomorphism of
  the covers, even if the signed sets differ.
* For $M\to E$ the torus point is sent forward by $f$, while the sign and
  all orbit coordinates are unchanged. The composite of the equivalence
  $D\to M$ and this map $M\to E$ is a lift for $π$ over $f$.
* For any two composable reductions, the composite of the given lifts is
  a lift for the composite reduction. Here the reduction of signed sets
  and the torus morphisms both compose in forward order.

The hypotheses use the local `IsDoubleCover` and χ-existence properties
where indicated. For $M$ these are the usual local inputs on the same
torus $S$, and its χ-data and norm tests are precisely those of $E$.
The quadratic restriction for $D\to M$ is thus the one for $D\to E$.
Uniqueness with the signed presentation formula in `ReductionLiftStatement`
identifies the exhibited composites with the canonical lifts. The product
comparison underlying composition uses the tower law on field units.
`ReductionDualStatement` gives the dual composition in reverse order.
