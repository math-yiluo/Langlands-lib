# Proper Levi terms and change of places

`NonstandardChangeStatement` formalizes the implication of
Mœglin–Waldspurger, vol. 2, VII.9.6, pp. 930–931, using the local
comparison of VII.9.2–4 and the covering calculation of VII.9.5.

Fix a family `M` of presentations, a global nonstandard triple \(T\),
and finite sets of places \(V\subseteq S\). Assume correspondence for
`M` over every number field at every triple of strictly smaller induction
bound and every good set of places for that triple. For a presentation
of \(T\) at \(S\), take charts at \(V\) with the retained local data.
Suppose the inserted tests at the additional places match, and the two
`Expansion` formulas hold. Each expresses a coefficient at \(V\) as the
coefficient at \(S\) on the extended test plus the evaluation of a tensor
of proper terms. Assume `ProperExpansion` for these two tensors at every
identification of the retained local nilpotent distributions. Then
correspondence at \(S\) implies correspondence at \(V\).

## Inputs to the proper terms

`ProperExpansion` gives two finite sums with common weights. In each
pair of summands, the tensor at \(S\) is grouped into the additional
and retained factors. The additional factors are contracted against
weighted forms and the retained factors are mapped by induction. The
fields of `ProperLevi` specify the data for one pair.

* The common root action and matching give a proper Levi pair and a
  clearing of the dual centre map. The Galois quotient, centre lattices,
  measures and projected isogeny are as in `NonstandardCover`. At a
  triple of smaller bound with good places \(S\), the two covering
  pushforwards satisfy VII.4.6 with unit factors on the covers and
  commute with tensor transport.
* Induction of the retained distributions commutes with the specified
  transfer. The weighted forms split over corresponding finite families
  of tuples with the indicated squares of dual centres. Each local factor
  has the chart, support, stable subtraction and Levi comparison data
  of `Weighted.LocalTerm`.
* The regular Lie comparison at each such factor is the explicit
  `Langlands.Endoscopy.Weighted.PairedRegularIdentity` premise from the
  weighted fundamental lemma in `Endoscopy.Weighted`.

The conclusion uses the restricted comparison with its original local
measures. The geometric construction of the two expansions and the
covering maps is outside this implication.
