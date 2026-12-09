# Constant coefficients in the λ-adic comparison

`constantReductionSystem` applies the small étale constant-sheaf functor
to the inverse system of \(R/\mathfrak m^{n+1}\) as \(R\)-modules, where
\(\mathfrak m\) is the maximal ideal of the local ring \(R\). The adjacent
transitions are induced by \(\mathfrak m^{n+2}\subseteq\mathfrak m^{n+1}\)
via `Ideal.Quotient.factorₐ`. `constantSystem` specializes the tower to
\(R=\mathbb Z_\ell\), lifted to the universe of the scheme.

`baseCoefficientPresentation` takes the bottom finite intermediate field
in \(\overline{\mathbb Q}_\ell\). It uses the compatible rational and
integral ring equivalences of the Weil Conjectures package's
`Profinite.base_coefficient_condensed_identification`.
`baseCoefficientPresentation_embedding` identifies the resulting map from
the lifted \(\mathbb Q_\ell\) with the structural inclusion into
\(\overline{\mathbb Q}_\ell\).

`ConstantLambdaAdicComparisonStatement` states the existence of
`ConstantComparisonData` over an algebraic closure of a finite field
of characteristic different from \(\ell\). The data specialize
`ComparisonData` to this base presentation, require the constant tower
to be a lisse reduction system, and identify its bounded constructible
pro-étale realization with the coefficient unit on each separated
finite-type scheme. The integral adic limit models the completed
rank-one coefficient sheaf, and extension of scalars gives the rank-one
module over `Profinite.padicAlgClRingObj ℓ`.

On a proper scheme, `ConstantComparisonData.cohomologyUnitIso` composes
the general comparison with the image of the unit isomorphism under
`proEtaleCohomology`. It identifies the scalar-extended \(\lambda\)-adic
cohomology in degree \(i\geq 0\) with the degree-\(i\) part of
`boundedConstructibleLowerShriek` of the package unit to the point.
At a geometric point,
`ConstantComparisonData.stalkUnitIso` uses `leftDerivedUpperStarUnitIso`,
the zero-shift isomorphism, and `shiftedUnitEquiv` to identify the
scalar-extended inverse limit of level stalks with the scalar line
\(\overline{\mathbb Q}_\ell\). The line is lifted to the universe of point
morphisms and normalized by the identity of the point unit. Vanishing
in nonzero stalk degrees comes from `ComparisonData.stalkOffZero`.

Bhatt and Scholze identify the integral coefficient sheaf with the limit
of its reductions in *The pro-étale topology for schemes*, version 2,
Lemma 6.8.2, and identify lisse integral sheaves with their compatible
towers in Proposition 6.8.4(1). The constant tower specializes this
description to the free rank-one module and then extends scalars.
Their §6.7 gives the cohomological comparison
(`bhatt-scholze-2015-proetale-topology`).
Deligne's *Rapport sur la formule des traces*, SGA 4½, §§2.8–2.11,
gives the inverse-limit and localization convention used by `ComparisonData`
(`deligne-1977-sga4-half-cohomologie-etale`).
