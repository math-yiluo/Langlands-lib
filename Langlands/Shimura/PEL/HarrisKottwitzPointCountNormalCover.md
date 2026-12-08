# Normal tame covers on the point-count trait

Let \(V\triangleleft U\) be sufficiently small tame levels. The represented
forgetting map on the point-count trait carries the action of \(U/V\) by
inverse translation. `cmHarrisPointCountNormalCover` pulls back
`cmIntegralTraitTameTorsor` from the conjugate model along the inverse
model comparison of `cmConjugatePlaceModelIso`. The finite geometric
torsor property uses the generic-fibre comparison, rational and integral
representability, finite étaleness of the level maps, and the duality and
rigidity hypotheses of `cmIntegralTraitTameTorsor`.

The first projection of this pullback is an isomorphism because the
base change is along an isomorphism. Its composite with the model
comparison at \(V\) identifies the covering scheme with the
represented point-count model at \(V\). The pullback condition
identifies the projection with forgetting level. Naturality of the
model comparison carries the quotient action on the first pullback
coordinate to the inverse-translation maps on that represented model.

The model tower uses the moduli level arrows and base change along
`traitToPrimeLocal`. The pullback square for each level arrow gives
finite étaleness from `IntegralLevelMapFiniteEtaleStatement`.
