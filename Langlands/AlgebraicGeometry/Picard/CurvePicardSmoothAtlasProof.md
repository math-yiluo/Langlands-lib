# Smoothness of the relative Picard sheaf of a proper family of curves

`curvePicardSmoothAtlas` proves `CurvePicardSmoothAtlasStatement`.
It first applies `smooth_of_curvePicardPresentation` to show that
the scheme parameterizing the given stack atlas is smooth over the base.

The first smooth relation quotient replaces the isomorphism arrows by
their class relation on the atlas. Its smooth surjection gives smooth
projections from the resulting relation to the atlas. The second smooth
relation quotient produces the étale Picard class sheaf via
`arrowClassQuotientPicardIso`. This quotient supplies both the original
atlas as a smooth surjective cover and a scheme atlas that is étale and
surjective. Pulling the two covers back against each other gives a
scheme smooth over the base and smooth surjective over the étale atlas.
Smoothness descends to that atlas by
`smooth_of_smooth_of_surjective_of_smooth_comp`.

The smooth relation quotient satisfies fppf descent. The comparison
`RelativePicard.etaleFppfClassPresheafIso` and the isomorphism
`picardFunctorIsoClassSheafPresheaf` transport the atlas to `picardFunctor f`.

The use of the degree-two obstruction for line bundles follows Bosch,
Lütkebohmert and Raynaud, *Néron Models* (1990),
`bosch-lutkebohmert-raynaud-1990-neron-models`, §8.4, Proposition 2
(printed p. 232, PDF p. 239). The Lean argument uses the Artinian
criterion for the stack parameter scheme and descends its smoothness
through the groupoid presentation.
