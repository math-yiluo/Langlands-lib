# Weighted cardinality of finite groupoids

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §§8.1.2–4, pp. 136–137, and §8.1.11, pp. 139–140
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`),
counts rational objects of a quotient with their automorphism denominators.
The definitions in `Langlands.GroupoidCardinality` isolate the finite sum
that applies both to those groupoids and to general groupoids with weights.

For a category `C`, `IsFinite C` requires that every arrow be invertible,
that `Skeleton C` be finite, and that each endomorphism type be finite.
Here the points of the skeleton are the isomorphism classes of objects.
The object type itself may be infinite. An endomorphism in this setting is
an automorphism with a uniquely determined inverse, so counting elements
of `x ⟶ x` gives precisely the order of the automorphism group of `x`.

A `Weight C K` assigns values in `K` to objects and gives equal values
at the source and target of every arrow. For `h : IsFinite C`, the sum
`weightedCard h a` uses the representative `x` selected by `fromSkeleton C`
for each class and contributes `a.val x / (Nat.card (x ⟶ x) : K)` once.
The constant function one gives ordinary groupoid cardinality. The definition
uses field division. The identities below use characteristic zero, so every
automorphism order is invertible by finiteness and the identity arrow.

`BasicStatement` states three consequences of this definition.

* An equivalence `e : C ≌ D` into a finite groupoid makes `C` finite in
  this sense. Pulling a weight back along `e.functor` preserves the sum.
  The equivalence bijects classes and identifies endomorphism types, and
  the weight is unchanged on replacing a representative by an isomorphic one.
* The product of two finite groupoids is finite and the sum of an external
  product of weights is the product of the sums. Both the isomorphism
  classes and the automorphism groups decompose as products.
* For a finite group `G` acting on a finite type `X`, its `ActionCategory G X`
  is finite and the sum is the sum of the weights over `X` divided by `|G|`.
  Each orbit has `|G| / |Stab(x)|` points and the stabilizer is exactly the
  automorphism group. This abstracts the orbit calculation of Laumon–Ngô,
  *Le lemme fondamental pour les groupes unitaires*, Annals of Mathematics
  168 (2008), Appendix A.3, proof of Proposition A.3.1, p. 571
  (`laumon-ngo-2008-unitary-published`, SHA-256
  `b14685da6398b182796dfe6174ff2267e52a8ee3743a380dbc35fabcf546268f`).
  There is no freeness or commutativity hypothesis in this finite calculation.

The module states these identities. It makes no geometric finiteness
assertion and contains no cohomological trace formula.
