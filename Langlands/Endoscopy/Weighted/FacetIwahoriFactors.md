# Linear and translation factors of the chart normalizer

This module reduces the two assertions of `IwahoriWeylLiftStatement` to the
actions of the special point fixer in the normalizer and the centralizer of
the maximal split torus. The reduction uses the definition of specialness in
`FacetBase` and the generators in `FacetIwahoriHecke`.

Each allowed translation and each allowed Weyl motion extends to a permutation
by fixing the complement of the positions. The inverse is obtained by negating
the translation or inverting the Weyl element. The resulting permutations
belong to the generating set by taking the other factor trivial. For the Weyl
motion, `Transport.zero_mem_translations` gives the zero translation as in
[FacetHeckeMotion](FacetHeckeMotion.md). Lifts compose
and invert by the corresponding properties of `Carries`. Thus lifts of these
two families in a subgroup give lifts of every element in that subgroup's
action by induction on the generated group.

One can use the same maximal split torus throughout. Indeed, two such tori in
the geometric chart torus commute after base change, hence by faithfulness
already over the local field. Maximality yields factorizations in both
directions, giving equal rational ranges and therefore equal normalizers.

For the converse in `Chart.lifts_of_factors`, let $g$ normalize the split
torus. Specialness gives a fixer $f$ inducing the same conjugation on the
split torus. Thus $f^{-1}g$ centralizes the torus and $f$ also normalizes it.
Under the two action hypotheses, $g=f(f^{-1}g)$ lifts a product of a Weyl
motion and a translation in that order. `Chart.Lifts.unique` supplies
uniqueness for this product.
