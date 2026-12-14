# The Langlands classification for groups of inner type

`Langlands.RealReductive.langlandsClassification` combines three theorems
at the same real reductive group and carrier universes.

* `langlandsQuotientUnique` identifies the largest proper submodule
  using the scalar matrix elements of the opposite intertwining integral.
* `langlandsQuotientInjective` characterizes equivalence of the quotients
  by conjugacy of their data under the maximal compact subgroup.
* `langlandsQuotientExhaustive` realizes every irreducible admissible
  Harish-Chandra module as such a quotient.

These are the three conjuncts of `LanglandsClassificationStatement`
in order. Each carries its own inner-type hypothesis. The kernel
description and classification follow Borel–Wallach, *Continuous
Cohomology, Discrete Subgroups, and Representations of Reductive Groups*,
second edition (2000), IV.4.4–4.6, printed pp. 84–85, and IV.4.8–4.11,
printed pp. 85–87.
