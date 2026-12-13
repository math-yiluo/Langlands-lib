# Lefschetz formula for positive Frobenius twists

`frobeniusCorrespondenceLefschetz` proves
`FrobeniusCorrespondenceLefschetzStatement` with the given four universe
parameters.

The proof first assembles the λ-adic comparison. The rational and integral
pushforward comparisons give the proper λ-adic comparison. The comparison
of proper pushforward with pullback then gives cohomology pullback
compatibility. The pro-étale torsor trace identity supplies trace
compatibility. These cohomology comparisons, the coherent pullback
isomorphisms and the stalk comparison give the coherent realization.
The comparison reduction adds preservation of lisse systems, invertibility
of the level units, boundedness, the degree vanishings and the finiteness
and eventual vanishing of cohomology.

Apply `frobeniusCorrespondenceLefschetz_of_comparison` with these data,
`frobeniusCorrespondencePackage` and `etaleFirstLegFrobeniusContracting`.
The package identifies the realized global operator and the trace on each
contracting open lift. The contraction result supplies such opens for
positive Frobenius powers. The reduction applies Lefschetz–Verdier to the
fixed locus, identifies the local terms on those opens and descends the
equality of traces through the injective scalar maps.
