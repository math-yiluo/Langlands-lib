# Testing cohomology by pair module maps

This module supplies a linear description of the classes that occur when a projective test is applied to a complex of right adjoints. The constructions are internal to the comparison between compact types and cohomological induction.

`ModuleRep.IsProjectiveTest` requires lifting an arrow out of a fixed test through a morphism whose image contains its values. The two target modules can live in a different universe from the test. In `ModuleCochainComplex.HasMapCohomology`, the parameter space maps linearly to cocycles in the complex of arrows. Every cocycle differs from precisely one such representative by a boundary. `MapBoundary` uses zero in degree zero and the image of the preceding differential in positive degree.

* `IsCohomology.mapCohomology` identifies the parameter space with arrows into the cohomology module when the test is projective. The map from cycles to cohomology is equivariant by the compatibility in `IsCohomology`. Projectivity gives surjectivity on arrows, so choose a linear section there. A difference of two lifts maps to zero exactly when it lifts through the preceding differential, by the kernel formula and another application of projectivity. `mapBoundary_iff` treats the initial degree in the same argument by using the zero map into cycles.
* `IsRightAdjointComplex.mapCohomology` transports the representatives to the original complex with the test restricted along the pair map. The arrow equivalences commute with postcomposition by the differentials because the counits form a cochain map. Thus they preserve and reflect the cocycle and boundary conditions, including the zero boundary in degree zero. The unique parameter of a class is unchanged.

The auxiliary `lift_linear_family` chooses linear lifts of a family of vectors in the image of a linear map by applying projectivity over the field to its range restriction.
