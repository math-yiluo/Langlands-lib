# Computing a mass from a finite family of objects

A finite family meeting every isomorphism class can be easier to construct
than a system of representatives. This occurs in the last orbit calculation
of Laumon–Ngô, *Le lemme fondamental pour les groupes unitaires*, Appendix
A.3, proof of Proposition A.3.1, p. 571 (`laumon-ngo-2008-unitary-published`,
SHA-256 `b14685da6398b182796dfe6174ff2267e52a8ee3743a380dbc35fabcf546268f`).
The sum to be evaluated is the automorphism-weighted count of Ngô, *Le
lemme fondamental pour les algèbres de Lie*, §§8.1.3–4, p. 137
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).

`Langlands.GroupoidCardinality.PresentationStatement` states two derived
facts about `weightedCard`.

1. Let `C` be a groupoid and `r : I → C` a finite indexed family meeting
   every isomorphism class. `ArrowsTo r x` consists of an index `j` and an
   arrow from `x` to `r j`. If these types are finite for `x = r i`, then
   `C` has finitely many classes and finite automorphism groups. In
   characteristic zero its weighted cardinality is
   \[
   \sum_{i\in I} \frac{a(r_i)}{|\coprod_{j\in I}\mathrm{Hom}(r_i,r_j)|}.
   \]
   Indeed, in a class represented by `d` indices each denominator is `d`
   times the automorphism order. Each nonempty hom set is in bijection
   with the automorphism group by composition with a chosen isomorphism.
   The `d` equal terms therefore contribute one copy of the class weight
   divided by that order. This also accounts for repeated identical objects.
2. Applying a field homomorphism to the sum gives the sum with the
   transported weight `Weight.map`. This follows from preservation of
   finite sums, natural number casts and field division. The identity
   holds for Lean's total division in every characteristic. Interpreting
   denominators as invertible requires their images to be nonzero.

Neither clause requires the object type of `C` itself to be finite.
