# The finite-length categories of fixed support size

For a connected reductive group over a nonarchimedean local field, choose a
maximal split torus and a generic cocharacter. In
`Langlands.Aubert.General.RationalPointFamily`, `Connected.Rank` is the full
subcategory cut out by `rationalFiniteRank`. A smooth complex representation
of the actual rational points has finite length and each irreducible
subquotient belongs to a cuspidal series indexed by a set of $t$ simple
relative roots. The indexing set may vary among constituents. Thus several
association classes and inertial components can occur at one rank.
`rationalRankInclusion` forgets the rank condition.

This is the finite-length connected version of the support-size convention
in Cheng–Kaletha, *The Aubert and Bernstein involutions for disconnected
groups*, arXiv:2607.10660v1, proof of Proposition 3.8.3, pp. 42–43. The
construction uses `Twisted.RankFaceIso` and the following internal arguments.

* `SmoothRep.finiteLengthProperty_isSerreClass` uses injectivity and
  surjectivity over the group algebra. For extensions, identify the third
  term with the actual quotient by the image and apply additivity of
  `repLength` to that quotient sequence.
* The intersection with the Serre class `irreducibleSubquotientsProperty`
  for the specified size is again Serre. Binary biproducts give binary
  products in this class. Closure under finite products then gives the
  inherited abelian structure. Preservation of kernels and cokernels by the
  inclusion into smooth representations gives preservation of finite limits
  and colimits by additivity.
* Choose a linear order on the simple roots for `Connected.action`. This is
  the restriction of `rationalAubertFunctor`, using
  `rationalAubertFunctor_finiteRank`. Its composite with the rank inclusion
  agrees definitionally with inclusion followed by `rationalAubertAction`.
  `Connected.actionIso` lifts `rationalAubertRankIso` through the fully
  faithful inclusion. The terminal action is an equivalence by
  `rationalRankAction_isEquivalence` applied to `rationalAubertExact`, so
  the restriction is an equivalence as well. This argument does not use
  natural involutivity.
