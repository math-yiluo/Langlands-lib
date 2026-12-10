# The Langlands classification of linear real reductive groups

The classification statements apply to groups of inner type. The inducing data and
quotient predicates are defined in `LanglandsClassification.Data`.

- `LanglandsQuotientUniqueStatement` gives the largest proper submodule as the kernel of
  the intertwiner to the opposite induction. In the right covariance convention,
  this intertwiner evaluates on a smooth function \(F\) by integrating \(F(gn)\) over
  \(n\in\overline N\). Reversing the regular element defines the opposite chamber with
  the same inducing group and exponent. The statement gives the irreducible quotient
  of the Harish-Chandra module by this kernel and its uniqueness up to equivalence.
- `LanglandsQuotientInjectiveStatement` compares irreducible quotients up to
  \((\mathfrak g_{\mathbb C},K)\)-equivalence. The conjugation condition transports the
  parabolic subgroup, split subspace, exponent, and inducing representation by the same
  element of \(K\).
- `LanglandsQuotientExhaustiveStatement` gives a datum for every irreducible admissible
  Harish-Chandra module. `LanglandsClassificationStatement` states the conjunction.

Knapp, *Representation Theory of Semisimple Groups* (1986), §VIII.15, printed pp. 266–267,
and Theorem 8.54 give the classification. Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups* (2000), IV.3–IV.4, printed pp. 81–86,
give the intertwining integral and the largest proper kernel, especially IV.4.3 and
IV.4.5–IV.4.6. Their left covariance formula becomes the right covariance formula by
inverting the argument. Langlands, *On the Classification of Irreducible Representations of
Real Algebraic Groups* (1973), printed pp. 52–53 and 58, gives the quotient, disjointness
and exhaustion.

The statements in `Langlands.RealReductive` concern Harish-Chandra modules of
linear real reductive groups. `LanglandsQuotientUniqueStatement` and
`LanglandsClassificationStatement` in
`Langlands.Aubert.General.RepresentedParabolic` concern the non-archimedean
classification.
