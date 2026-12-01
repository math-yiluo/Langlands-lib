# Naturality of the degree-two de Rham product isomorphism

For a morphism \(a\colon X\to Y\) of smooth separated schemes with compatible
finite affine covers, `exteriorCechH2Pullback` (module
`AffineCechDeRhamChernPullback`) is the induced map of explicit degree-two
relative de Rham modules `H2`.

In the setting of `AffineDeRhamProductPullback` (two fibre products
\(P=X\times_RY\) and \(P'=X'\times_RY'\), morphisms \(f\), \(g\), \(k\) with
\(p_1k=fp_1'\) and \(p_2k=gp_2'\), and compatible chart assignments), assume
also that \(P\) and \(P'\) are smooth and separated over the base, and take the
low-degree Alexander–Whitney comparison
`Bicosimplicial.AlexanderWhitneyLowDegreeQuasiIsoStatement` as an argument.
`productTensorH2Iso_comp_pullback` states that the square

\[
H^2(K\otimes L)\xrightarrow{\ \sim\ }H^2_{\mathrm{dR}}(P),\qquad
H^2(K'\otimes L')\xrightarrow{\ \sim\ }H^2_{\mathrm{dR}}(P')
\]

formed by `productTensorH2Iso` for the two products, the map induced on
degree-two cohomology by `tensorOfTotalsMap` of the two factor pullbacks, and
`exteriorCechH2Pullback` along \(k\), commutes. `productTensorH2Iso_pullback`
is the same statement on elements.

## Proof

`homologyMap_natural_of_cochains` is a statement about arbitrary maps of
complexes: if the degree-two isomorphisms are given on classes of cycles by
maps of cycles, and the two composites of the underlying cochain maps agree on
the cochains of these cycles, then the corresponding square of maps on
degree-two cohomology commutes. It uses the surjectivity of the projection from
cycles to cohomology, the naturality of that projection and of the cycle
inclusion, and the injectivity of the cycle inclusion.
`homologyMap_comp_natural_of_cochains` is the same statement after
composing with the explicit quotients.

The cochain hypothesis for the product isomorphisms is
`productTensorCycles_pullback_comparison`. On a cycle of the tensor complex it
follows from `productTensorCycles_iso_value` (the regrouping on cycles is the
regrouping equivalence on cochains), `productTensorToAffineCover_apply`
(the comparison is the regrouping followed by the Alexander–Whitney
comparison) and the cochain-level naturality
`productTensorToAffineCover_pullback`. The factorization of
`productTensorH2Iso` is `productTensorH2Iso_hom`.

The generic lemmas are stated for complexes indexed by the shape
`ComplexShape.up ℕ`, the shape of the total and tensor complexes to which they
are applied.
