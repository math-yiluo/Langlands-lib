# Integral cohomology of finite étale levels

Integral cohomology of a degree-zero module is Ext from the regular module.
Forgetting the integral module structure identifies this Ext with the
cohomology of the underlying abelian sheaf by `integralExtToProEtaleH`.
In degree zero the map is evaluation on the unit of the regular module.
Tensoring with the integral ring sheaf preserves monomorphisms by
`preservesFiniteLimits_tensorLeft_padicIntegersRingObj_of_algebra`.
The free-module and forgetful adjunction then shows that the forgetful
functor preserves injectives, so `Functor.bijective_mapExtComp` applies.

`integralLevelAbMap` uses `forgetComparisonIso` to identify the underlying
discrete level and then applies `levelUnit`. The composition of
`EtaleCohomologyExt.cohomologyExtIso`, `extToProEtaleH` and cohomology of
`integralLevelAbMap`, followed by the inverse of `integralLevelCohomologyToAb`,
gives `integralLevelCohomologyAddHom`. It is natural in the coefficient
sheaf by functoriality of these maps. The resulting equivalence
`integralLevelCohomologyAddEquiv` uses quasi-compactness, quasi-separatedness,
and invertibility of the level unit for the coefficient sheaf in question.

The étale-to-pro-étale comparison used here is Bhatt–Scholze,
*The pro-étale topology for schemes*, Corollary 5.1.6, printed p. 35.
