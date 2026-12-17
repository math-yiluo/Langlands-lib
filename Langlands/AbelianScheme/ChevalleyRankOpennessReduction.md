# An openness criterion for affine rank bounds

`Langlands.AbelianScheme.ChevalleyRankOpennessReductionStatement` is an
internal reduction of the affine rank assertion in Ngô's Lemma 5.6.3 for
smooth commutative group schemes with geometrically connected fibres.
It gives openness of the locus of affine rank at most `n` over any scheme,
assuming the following three statements.

* `ChevalleyRanksWellDefinedStatement` gives existence of the ranks,
  independence of the geometric point above a fixed point, and local
  constancy of the sum.
* `ChevalleyRankDvrSpecializationStatement` transfers an affine rank upper
  bound from the closed point to the generic point over a DVR.
* `ChevalleyRankGenericBoundStatement` gives a neighbourhood of the generic
  point on which such a bound continues to hold on the spectrum of an
  integral domain of finite type over `ℤ`, assuming well-defined ranks.

The reduction is motivated by Nagata's openness criterion on a Noetherian
spectrum. The DVR hypothesis should yield stability under generalization,
and the generic bound should give a relatively open neighbourhood on every
irreducible closed subset. Approximation by a group over a finitely
generated subring allows one to use this criterion on arbitrary affine
bases. This module states the implication.
