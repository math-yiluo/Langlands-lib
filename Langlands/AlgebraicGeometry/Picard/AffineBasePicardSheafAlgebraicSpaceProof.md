# Constructing the Picard algebraic space over an affine base

`affineBasePicardSheafAlgebraicSpace` proves
`AffineBasePicardSheafAlgebraicSpaceStatement`. It builds an étale atlas for
the fppf Picard sheaf of a proper flat family of finite presentation over an
affine base with geometrically reduced and connected fibres.

In `hasLocallyFiniteTypeSmoothSchemeAtlas_of_affineBase`,
`hasProperFlatFiniteTypeModel` descends the family to a proper flat morphism
over an affine scheme of finite type over \(\mathbb Z\).
`finiteTypePicardStackAtlas` gives the Picard stack of the model a smooth
scheme atlas locally of finite type, and
`PicardGroupoid.hasLocallyFiniteTypeSmoothSchemeAtlas_of_isPullback`
pulls the atlas back to the original base.

In `hasSmoothRelativeAutomorphismSchemes_of_geometricallyReducedConnected`, the theorem
`AlgebraicGeometry.bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected`
applies to \(T\times_S X\to T\) for each test scheme \(T\). Pullback is therefore a bijection on global
units. Pulling back the coordinate unit of \(\mathbb G_m\) gives the universal
relative unit, and `RelativeGlobalUnits.fromUniversalUnitIsoOfAffine` constructs
the corresponding presheaf isomorphism. The multiplicative group's smoothness
and `PicardGroupoid.hasSmoothRelativeAutomorphismSchemes_of_unitScheme` supply
smooth automorphism schemes over every test scheme.

The fpqc stack property for line bundles and the two atlas inputs allow
`smoothAutomorphismEtaleAtlas` to construct a representable diagonal and an
étale surjective scheme atlas for the étale Picard class sheaf. The theorem
`AlgebraicSpace.etaleAtlasFppfSheaf` shows that this sheaf also satisfies fppf
descent. The canonical étale-to-fppf comparison and
`picardFunctorIsoClassSheafPresheaf` transport the diagonal and atlas to
`AlgebraicGeometry.picardFunctor f`.

The representability assertion specializes Bosch, Lütkebohmert and Raynaud,
*Néron Models* (1990), `bosch-lutkebohmert-raynaud-1990-neron-models`,
§8.3, Theorem 1 and the following paragraph (printed p. 223, PDF p. 230).
