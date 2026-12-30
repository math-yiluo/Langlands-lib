# The Iwasawa decomposition of a chart at the origin

`Langlands.Endoscopy.Weighted.Facet.originIwasawa` proves
`OriginIwasawaStatement` of `OriginIwasawa`. The witness for a chart from
Weyl words is the family `T.rootElements` of `OriginAdjointPolynomial`,
using the signed model supplied by `OriginMatrixWeights`. This single
family works for every regular integral linear form and every allowed
order of its positive roots.

Pull back the subgroup `C.splitStabilizer 0` along `C.atChart`. Each
ordinary Chevalley root point of integral parameter $s$ maps to the signed
chart element with parameter $\epsilon_a s$, since $\epsilon_a^2=1$.
That parameter is integral, so `SignedModel.stabilizes` gives the
hypothesis `ContainsIntegralRoots` of `OriginChevalleyIwasawa`.

Transport the given linear form to the character lattice of the pinned
torus. The perfect lattice pairing represents it by a cocharacter. Its
pairings on the roots agree with the original form, so it is generic.
The split pinning rules out higher multiples of roots. Hence the prescribed
list, read through the chart's root index equivalence, enumerates exactly
the indivisible positive roots. Its lack of repetitions gives injectivity.

Apply `ContainsIntegralRoots.ordered` over the separable closure to the
preimage of the geometric point. The torus factor maps to `C.point`,
and the last factor maps into the stabilizer by its definition as a
pullback. For each position in the list, take the Chevalley coordinate of
the root factor and multiply by the corresponding sign. Extend these
parameters along the injective list indexing map to a function on all
roots. Mapping the ordered product into the chart gives exactly the list
product required by `Chart.RootElements.Iwasawa`.
