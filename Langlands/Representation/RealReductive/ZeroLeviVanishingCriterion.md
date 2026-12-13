# Discrete series from the regular model and cusp space vanishing

`ParabolicPair.zeroLeviVanishingCriterion` derives the discrete-series
criterion for a zero Levi $M$ of inner type from a nonzero smooth member
of its square-integrable regular model. The model has prescribed left
compact relations and a cofinite central annihilator. The hypotheses on
the norm-one group of $M$ are `DiscreteCoefficientCuspidalityStatement`
and `CuspidalVanishingStatement`. This variant of `ZeroLeviRegularCriterion`
uses only cusp space vanishing in the absence of compact Cartans. It does
not require a regular moment on a compact Cartan.

The proof separates two arguments used in the embedding of Langlands,
§4, Lemma 4.10.

* `exists_discreteSeries_of_admissible_regular_subrepresentation` starts
  with a nontrivial unitary admissible representation in the right
  regular representation of the zero Levi. Project a nonzero compact-finite
  vector to an irreducible summand. Its embedding gives square integrability
  of coefficients by `rightRegularSquareIntegrability`. Transport Haar
  measure along `zeroLeviZeroGroupEquiv` and use uniqueness up to scale.
  Separability and `isDiscreteSeries_of_linearIsometryEquiv` then give the
  result in the specified Hilbert space universe.
* `hasCompactCartan_of_discreteSeries_of_vanishing` applies on any inner-type
  group equal to its norm-one group. A compact-finite nonzero vector has
  inverse diagonal coefficient nonzero at the identity. If the coefficient
  is a cusp form, vanishing without a compact Cartan forces the existence
  of a compact Cartan.

For the regular model, continuity and full support of Haar measure ensure
that the smooth member stays nonzero in the Hilbert space. Admissibility
and unitarity follow from `centralRegularAdmissibility` and
`centralRegularSubspace_isUnitary`. The first argument gives an irreducible
discrete series. Its split character is trivial because the split component
of the zero Levi is trivial. `discreteSeriesSliceReduction` gives a discrete
series of the norm-one group, where the second argument applies. Thus both
sides of the existence equivalence hold. The infinitesimal character clause
follows from `discreteSeriesInfinitesimalCharacterReduction`.
