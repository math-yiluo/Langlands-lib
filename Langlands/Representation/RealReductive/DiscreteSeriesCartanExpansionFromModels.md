# The Weyl expansion from discrete-series models

`HasDiscreteSeriesParameterModel` asks that a representation π be equivalent to a
representation σ satisfying `IsDiscreteSeriesOfParameter` for some compact Cartan,
regular parameter and Haar measure. Equivalence means a bounded linear isomorphism
intertwining the two actions. The Hilbert spaces may belong to different universes.
This internal predicate isolates the part of `SemisimpleDiscreteSeriesParametrizationStatement`
needed to pass from a classification up to equivalence to the character of a given action.

## Transport of the character

Fix a group of inner type, an irreducible discrete series π at a Haar measure μ,
and a compact Cartan 𝔱. Given a model, identify the two Borel structures, conjugate
its Cartan to 𝔱 by an element of the maximal compact subgroup, and transport the
parameter and formula by `isDiscreteSeriesOfParameter_cartanConj`. The trace identity
survives rescaling the Haar measure by `IsRegularCharacterFunction.of_isHaarMeasure`.
For each test function, `hasTraceOn_of_continuousLinearEquiv` now gives the same trace
for π. The unitarity and coefficient hypotheses come from π itself. Thus π has a
parameter at 𝔱 and μ. In the same Hilbert universe, the converse follows by taking
π as its own model. Quantifying over π gives `hasDiscreteSeriesParameterExhaustion_iff_models`.

## The two inputs to the expansion

Both arguments use `exists_weylAlternatingExpansion_of_isNondegenerateLimitModuloSplit`
for the limit case. For discrete series there are two routes.

* `discreteSeriesCartanExpansion_of_sliceFormulas` applies the compact Cartan
  character statement for the identity component of `⁰G` via
  `exists_weylAlternatingExpansion_of_discreteSeries_of_slice`.
* `discreteSeriesCartanExpansion_of_derived_models` assumes the compact central
  product statement on that component and the existence of models on connected
  semisimple groups with finite centre and compact Cartan in the indicated linear
  class. On the derived group the transport above supplies exhaustion at the
  Cartan and measure provided by the product decomposition. The transfer in
  `CompactCentreDiscreteSeriesExhaustion` gives the character formula on the
  component, whose split Lie algebra is zero. Apply it to one irreducible
  constituent of the restricted representation. The constituent formula in
  `EllipticCartanConstituentFormula` gives the ambient Weyl alternant.

`discreteSeriesCartanExpansion_of_semisimpleParametrization` supplies the models from
just the exhaustion clause of semisimple parametrization. The arguments work for
either component structure of `⁰G`. The lemma `DiscreteSeriesCartanExpansionStatement.disconnected`
specializes the conclusion to `DiscreteSeriesCartanExpansionDisconnectedStatement`.
