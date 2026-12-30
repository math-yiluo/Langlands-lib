# Two applications of stable covering in global descent

MW VII.5.8–9, pp. 828–832, applies VII.4.6 to the connected centralizer
and to the group \(\bar H\). The resulting tests on the two simply
connected covers occur in the same nonstandard comparison of VI.5.6
(pp. 698–699). `CoveringApplicationStatement` gives a conditional
reduction of `DescentCorrection.Local` at a given test and pair. It uses
the covering comparisons, chart lemmas and their inputs explicitly as
propositional premises.

For each admissible triple above the pair, `Charts` gives a nonstandard
row in the strict range of the induction and the following data.

* On the centralizer side, `Central` retains the determinant, Tamagawa,
  Weyl and component identifications of `DescentCorrection.Covering`.
  It supplies a realized covering family, a nonzero common covolume,
  stability on the simply connected group and matching descent and
  exponential representatives as in `CoveringCentralizer`.
* On the \(\bar H\) side, the pullback belongs to a covering model of
  `CoveringSpecialization`. The product record used in this hypothesis
  specifies its pullback map. No product identities for that record are
  assumed. The hypotheses on the local branches, finite expansions and
  regular rows are those of `CoveringBranches`.

Assume the local parameter diagrams, the descent germ support and
insertion properties for proper endoscopic terms, and the analogous
centralizer support for eligible principal terms. Assume the nonstandard
correspondence below the given dimension. The conclusion supplies both
the scalar evaluation with inverse ordinary Tamagawa number on the
connected centralizer and a product satisfying `DescentIndividual.Product.Laws`
at the same row. In particular it uses the common split covolume on
the centralizer side and the inverse Tamagawa number of \(\bar H\)
on the product side.

The construction takes the coefficient systems in a common universe.
The geometric existence of the input models, local orbital transfer,
support and the induction hypothesis remain separate questions.
The subsequent component comparison is outside this statement.
