# Lowest compact type from the Blattner model and elliptic moments

`semisimpleDiscreteSeriesLowestKTypeReduction` proves
`SemisimpleDiscreteSeriesLowestKTypeReductionStatement`. The implication
combines the model approach to the lowest compact type with identification
by the regular character. Compare Borel–Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups* (2000),
II.5.1, printed p. 40, and Knapp, *Representation Theory of Semisimple
Groups* (1986), Theorem 9.20, printed pp. 310–311. The multiplicity
calculation is the one in Wallach, *Real Reductive Groups I* (1988),
§6.7.6(2), printed p. 201.

`exists_equivalent_blattnerModel_ofParameter` applies to a connected
group. Given a labelled discrete series, construct a model by the assumed
integral construction, cover and descent results. Globalize and label it
using the strict coinvariant criterion, regular character and compact
trace hypotheses as in `BlattnerModelIdentification`. The identity
normalizer element witnesses conjugacy of the parameter with itself.
The formula comparison and elliptic orthogonality hypotheses therefore
give an equivalence with the original representation. Restrict this
equivalence to Harish-Chandra spaces and compose with the globalization
equivalence. This works for any specified Harish-Chandra actions on the
original space.

Transport the Blattner spectrum by that composite and apply the assumed
bottom weight theorem. Rewriting the compact highest weight spaces gives
both dimension one at $\lambda+\rho-2\rho_c$ and the positive-root
support bound for every nonzero highest space. The semisimplicity and
finite centre hypotheses of the conclusion are unused.

For canonical actions `isFullSliceRegularSeed_of_equivalent_blattnerModel`
also obtains the scalar centre action needed for translation. The Lie
intertwiner commutes with the enveloping algebra action, so the model's
central scalar acts on every vector of the target by surjectivity. The
infinitesimal character condition identifies that scalar with the compact
Cartan central character. Rewriting twice the compact half sum puts the
bottom weight calculation in the form required by `IsFullSliceRegularSeed`.
