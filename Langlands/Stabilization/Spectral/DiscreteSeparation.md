# The discrete term at fixed spectral data and at fixed radius

`DiscreteSeparationStatement` combines the height-zero formula of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1206, with the ordinary comparison to Arthur, *The Endoscopic Classification of Representations*, §3.1, (3.1.1)–(3.1.2), p. 124. Absolute convergence and passage to a prescribed radius are additional analytic assertions. Page 1206 gives the grouping over all pairs at zero.

## The coefficient

Fix a normalized datum and an actual proper family, with `ProperInputs` and finite enumerations. The first assertion includes `ProperFamily.Separates`. On any height-zero slice, at each label $s=(\nu,c^V)$, the normalized Fourier coefficient has the form
$$
 I_\nu(c^V,0,f)=\operatorname{tr}\big(P_s X_f U\vert_{\operatorname{im} P_s}\big)+R_s(f).
$$
Here the tests are `IsRestrictedTensor` at adelic levels and a finite set $V$. The operator $X_f$ integrates the canonical action against the normalized slice test, $U$ is the twist and $P_s$ projects onto the span selected by `levelSelectedParts` at `canonicalLabel`. This last label accounts for the split character and equals $s$ for trivial split character. The central determinant factor is included once in the normalization. The selected space includes any selected residual discrete summands.

The remainder is `orbitSum`, built from the proper fibre operators. Each is trace class, and the remainder agrees with the integral of the proper `mwSum` for every realizing transfer and standard return. The latter uses the reciprocal rational Weyl order for one representative per Levi class, correcting the printed multiplier on p. 1205 as explained in [ProperCoefficient](ProperCoefficient.md). The operator separation is the one in `SeparatesAtEveryLabel` from [TraceCriterion](TraceCriterion.md).

## Absolute convergence

`ProperFamily.SumsAtRadius` uses an archimedean Cartan frame and any set $E$ of pairs of infinitesimal characters and complex algebra characters of the away level Hecke algebra. The map `heckeLabel` records the latter on double cosets with level volume one and extends by zero off the away group. For every integrable restricted tensor and every $b\in\mathbb R$ the statement asserts
$$
 \sum_{(\nu,c^V)\in E,\ \|\operatorname{Im}\nu\|=b}|I_\nu(c^V,0,f)|<\infty.
$$
The sum of the coefficients equals `atRadius` for the image of $E$, in particular for the full set of pairs. Each summand uses the proper terms assembled at its own label. Any reference label can be used to assemble the terms in `atRadius`. This form of the assertion imposes no twist stability on the outside level. When the level is preserved by the twist and the twisting character is trivial there, `ProperFamily.Separates` also gives the full radius distribution by summing over the invariant pairs alone.

## Simultaneous realizations

For a smooth connected reductive group over a number field with Euclidean height coordinates, the second assertion supplies induction data of the specified dimension with a common Iwasawa compact, an ordinary proper family, the inputs and finite enumerations. `GivesArthurComponent` identifies the grouped ordinary contribution, including equality of the selected traces in the two operator orders described in [ArthurComponent](ArthurComponent.md). For every normalized datum whose twist comes from a group scheme automorphism and whose character is continuous and trivial on rational points, `SeparatesTwist` supplies a family with the same Levis, source parabolics and untwisted right actions. The third assertion specializes to the ordinary and pinned data of $\mathrm{GL}_n$, $n>0$, with $g\mapsto J\,{}^tg^{-1}J^{-1}$. The first assertion applies to each of the families so obtained.

The analytic origin of the all-rank formulation is the reduction of [CanonicalSeparation](CanonicalSeparation.md) to discrete trace class for the group and the inducing Levis. For arbitrary sets of pairs, the counted spectra in [CountedSeparation](CountedSeparation.md) give the corresponding radius sums. The statement itself assumes no trace estimate on the whole discrete spectrum and no dimension bound on the selected space.
