# From a Blattner model to a discrete series

This module separates the algebraic construction from its analytic use.
`exists_blattnerModel_of_cover` assumes the integral construction, the
compact Cartan cover and descent. It pulls a regular Harish-Chandra
parameter up to the cover, applies the construction there with the integral
half sum, and retains the descended model. This combines the construction
of Wallach, *Real Reductive Groups I* (1988), §§6.7.6–6.8.2, printed
pp. 200–203, with the cover argument of Knapp, *Representation Theory of
Semisimple Groups* (1986), Theorem 9.20, printed pp. 310–311. The three
inputs are hypotheses, including the assertion that descent preserves the
model properties.

Two transport lemmas apply to any equivalence of `(𝔤,K)`-modules.
Pull back a nonzero eigenfunctional on the target by the equivalence.
Surjectivity preserves nonvanishing, Lie equivariance preserves the weight,
and functoriality of the first nilradical power preserves the vanishing
condition. Thus strict inequalities on source coinvariant weights hold on
the target. For a compact Cartan, the induced map on each compact highest
weight space is bijective by injectivity and exactness of the highest space
construction. Finite dimensionality, vanishing and the dimension formula
therefore transfer with the same Weyl action and signs.

`IsBlattnerModel.exists_discreteSeries` applies
`UnitaryCompletion.exists_isUnitaryGlobalization` to the positive form,
using infinitesimal skew symmetry on real Lie algebra elements. This is
the globalization step of Wallach I, Lemma 6.A.4.1 and Theorem 6.A.4.2,
printed pp. 220–224. The resulting equivalence with the canonical
Harish-Chandra module carries over the strict inequalities. Irreducibility
passes to the globalization. For an inner type group with `⁰G = G`, the
assumed strict coinvariant criterion now gives discrete series for the
given Haar measure. For the analytic background to this last hypothesis
see Wallach I, printed pp. 116, 138–139 and 154–155.
