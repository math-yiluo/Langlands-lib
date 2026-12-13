# Local regularization for compact-finite Eisenstein sections

`kpEisensteinLocalRegularizationKFinite` proves
`KPEisensteinLocalRegularizationKFiniteStatement`. In both hypotheses on the continuation
and in the conclusion, the section belongs to `kpEisensteinSections` and is finite under
the inverse image of the archimedean standard compact subgroup. The ambient function space
and the arbitrary restricted-product cocycle data are those of
`KPEisensteinLocalRegularizationStatement`.

For each such section and each parameter, the theorem gives a neighbourhood and one
holomorphic scalar denominator with nonzero germ. On the intersection with the given domain
of holomorphy, multiplying the continued series by this scalar gives a pointwise holomorphic
numerator. Every line jet of the numerator is a smooth metaplectic form. Its Borel constant
term depends holomorphically on the parameter and taking this constant term commutes with
all the line derivatives.

## Proof

The hypotheses give information only on compact-finite sections. The comparison in
`isKPFrechetMeromorphic_of_compactFiniteSection` adapts the proof of
`kpCoverFrechetContinuationKFiniteReduction` to the given continuation of a single section.
The section is automorphic for the covered standard Borel by
`isCoverAutomorphicFunctionOn_kpArchimedeanFiniteEisensteinSections`. Apply
`coverEisensteinMeromorphicContinuation` to it and change to diagonal coordinates using
`kpBorelParameterEquiv`. Continuous evaluations on the local uniform growth spaces give
a common domain of scalar meromorphy by `exists_isMeromorphicOn_of_local`. Both continuations
agree with the defining series sufficiently far into the dominant chamber, so
`IsKPEisensteinContinuation.eqOn` identifies them on the open dense intersection of their
domains. `IsKPFrechetMeromorphic.congrOn` then transfers the local Fréchet representatives.

The matrix embedding from `exists_kpMatrixEmbedding` compares the growth bound of these
representatives with the adelic bound for smooth metaplectic forms. Genuineness extends
from the dominant chamber by scalar meromorphic uniqueness. For each central element,
`exists_differentiable_kpEisensteinSeries_centerInclusion` gives the entire eigenvalue
in the chamber. `envelopingDerivative_eq_of_frechet` propagates that identity to the
specified domain using the single-section comparison and `coverUniformGrowthTaylor`.

Finally `exists_localRegularization_of_frechet` clears the denominator in a local Fréchet
representative. Taylor coefficients stay in the space of uniform moderate growth and
the central identities give center finiteness of the jets. The Borel average uses a
continuous compatible lift and a covolume-one measure. Its evaluation is a continuous
linear functional on this space, giving holomorphy and the asserted derivative identity.
