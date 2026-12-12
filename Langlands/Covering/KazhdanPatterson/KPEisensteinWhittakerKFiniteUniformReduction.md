# Integrating the compact-finite Eisenstein series

`kpEisensteinWhittakerContinuationKFiniteStatement_of_uniform` deduces
`KPEisensteinWhittakerContinuationKFiniteStatement` from
`KPEisensteinUniformHolomorphyKFiniteStatement`. It implements the passage from the
analytic properties of the series to parts 1 and 3 of Kazhdan and Patterson, *Metaplectic
forms*, Theorem II.2.3, p. 121. The argument follows `KPEisensteinWhittakerUniformReduction`
for a single section `f` in the restricted space `S`. This allows the hypotheses on the
continuation and residue to be imposed only on `S`. No translation or intertwining of
sections is involved.

## Passage through the Whittaker integral

`kpEisensteinWhittakerContinuationKFiniteProperties_of_uniform` first works with an
arbitrary cover of the indicated form and a separate hypothesis on the positive limit of
the shifted product. Choose a continuous unipotent lift compatible with the rational
splitting and a covolume-one adelic Haar measure. Continuity and rational invariance give
the formula for the Whittaker coefficient as `borelWhittakerDomainIntegral` on `U` by
`borelWhittakerCoefficient_eq_patternIntegral`.

`exists_differentiableOn_borelWhittakerDomainIntegral` integrates the locally uniform
holomorphic extensions. The fundamental domain is contained in a compact set, so the
bounds in the uniformity hypothesis suffice. Applying this first on `U` and then with a
local analytic denominator yields meromorphy. In the latter application the proof chooses
a connected ball on which the denominator is analytic and uses its nonzero germ. Applying
the same integral lemma to the shifted product gives the normalized holomorphic extension
in the required chamber away from the root hyperplanes. The domains of agreement are
dense by `dense_setOf_forall_analyticAt_affine` and openness and density of `U`.

## Identification at zero

Take an exceptional character and a residue `θ` on `S`. The uniform extension `H` of the
series multiplied by the inverse unshifted product has `H 0 = θ f`. Indeed, the filter of
approach through the unshifted regular domain is nontrivial, and the two pointwise limits
agree by uniqueness. `continuous_of_locallyUniform` gives continuity in the group variable
at parameter zero. Rational invariance passes through the same limit. The domain integral
of `H 0` is therefore the Whittaker coefficient of `θ f`. Continuity of the holomorphic
integral gives the quotient limit after multiplication by the shifted product, restricting
both limits to the simultaneous regular domain. For the Hilbert symbol cover,
`kpWeil_tendsto_normalizingProduct` supplies the positive real limit of this shifted product.
