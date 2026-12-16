# Weighted cardinality under equivalences, products and finite actions

`Langlands.GroupoidCardinality.basic` proves the three clauses of
[`BasicStatement`](../GroupoidCardinality.md). The proof works directly with
`weightedCard`. For a representative \(x\) of an isomorphism class, the
summand is \(a(x)/|\operatorname{End}(x)|\). Every arrow in the groupoid is
invertible, so the denominator counts automorphisms.

## Changing representatives

`weightedCard_eq_sum` permits any finite family \(r : I \to C\) for which
\(i \mapsto [r(i)]\) is a bijection to `Skeleton C`. The proof reindexes the
sum by this bijection. The isomorphism from \(r(i)\) to the object chosen by
`fromSkeleton` preserves the weight by `Weight.invariant`. Conjugation by
the same isomorphism gives a bijection of endomorphism types via
`Iso.homCongr`, so their `Nat.card` values agree too.

## Equivalences and products

For an equivalence \(e : C \simeq D\), `IsFinite.of_equivalence` uses
reflection of isomorphisms to show that \(C\) is a groupoid when \(D\) is.
`Equivalence.skeletonEquiv` identifies their classes, and full faithfulness
identifies the endomorphisms of \(x\) with those of \(e(x)\). This transfers
both finiteness conditions from \(D\). In `weightedCard_pullback` we compute
the sum on \(D\) using the images of the chosen representatives of \(C\).
The numerator is then the pulled back weight by definition, and the same
bijection of endomorphism types gives equality of the denominators.

For the product category, take pairs of chosen representatives. Projecting
an isomorphism to the two factors proves injectivity on classes. Taking a
pair of isomorphisms from the representatives to the components of an
arbitrary object proves surjectivity. Invertibility holds componentwise,
and the endomorphism type of a pair is the product of the two endomorphism
types. These facts give `IsFinite.prod`. In `weightedCard_prod` the product
weight and `Nat.card_prod` make each summand the product of the two
individual summands. `Fintype.sum_prod_type` and `Fintype.sum_mul_sum` then
identify the two expressions as the same double sum. Neither proof needs
finitely many objects or cancellation of a denominator.

## The action formula

Let a finite group \(G\) act on a finite type \(X\). In the action groupoid,
an arrow with label \(g\) from \(x\) to \(x'\) means \(g x=x'\).
`IsFinite.actionCategory` uses `ActionCategory.objEquiv` and the surjection
onto the skeleton for finiteness of the classes. An endomorphism corresponds
to a stabilizer element by `ActionCategory.stabilizerIsoEnd`, hence each
endomorphism type is finite.

Write \(q : X \to \operatorname{Skeleton}(G\curvearrowright X)\) for the
class map. For a class \(s\) with chosen representative \(y\), `action_class`
identifies \(q^{-1}(s)\) with the orbit of the point underlying \(y\). In one
direction the inverse of an isomorphism to \(y\) supplies the group element.
In the other, a group element defines an invertible arrow from \(y\).
Combining this identification with `MulAction.orbitProdStabilizerEquivGroup`
and the stabilizer bijection gives
\[
 |G|=|q^{-1}(s)|\,|\operatorname{End}(y)|.
\]

`weightedCard_actionCategory` multiplies the claimed equality by \(|G|\)
and groups the sum over \(X\) by `Fintype.sum_fiberwise`. The group and each
endomorphism type contain an identity, so their finite orders are nonzero
in the characteristic zero field. For each class, cancellation and weight
invariance give
\[
 \frac{a(y)}{|\operatorname{End}(y)|}\,|G|
 = |q^{-1}(s)|\,a(y)
 = \sum_{x\in q^{-1}(s)} a(x),
\]
where \(a(x)\) denotes the weight of the object corresponding to \(x\).
Summing proves the formula for arbitrary stabilizers, including for an
empty action space where both sums vanish.
