# Additivity of weighted groupoid cardinality

`Langlands.GroupoidCardinality.PartitionStatement` formalizes the regrouping of the weighted count in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1 and the proof of Proposition 8.2.5, pp. 144–146. There the parts are indexed by cohomology classes and the last step on p. 146 sums their contributions.

Let \(C\) be a groupoid. Suppose every object belongs to exactly one of a finite family of parts, each closed under isomorphism. Write \(C_i\) for the full subcategory on the \(i\)-th part and \(\iota_i\) for its inclusion. If every \(C_i\) has finitely many isomorphism classes and finite automorphism groups, then \(C\) has these properties too. For every invariant weight \(a\) with values in a field,

\[
  \operatorname{weightedCard}(C,a)
   =\sum_i\operatorname{weightedCard}(C_i,\iota_i^* a).
\]

Closure under isomorphism keeps each isomorphism class in one part. Fullness preserves all automorphisms, so the summands have the same denominators before and after restriction. Empty parts are allowed. The identity uses the field division in `weightedCard` on both sides, even when the image of an automorphism order in the field is zero.
