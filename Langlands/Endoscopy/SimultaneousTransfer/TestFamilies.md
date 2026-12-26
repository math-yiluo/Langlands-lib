# Representatives for simultaneous stable families

This is a test function description of the three conditions in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.11, pp. 95–97. It applies to a `LocalFamily` in characteristic zero with the stated descent laws.

`AuxiliaryTests` has a function at each extended index. Each function belongs to the corresponding `Auxiliary.testSpace`. It is locally constant, transforms by the inverse auxiliary central character and has support with compact projection bound. The conditions `compatibleTests` are as follows.

* Each prescribed symmetry, with its transition multiplier on functions, preserves all stable orbital values at its index.
* For every relevant embedding the auxiliary constant term has the stable orbital values of the given function at the pair.
* For every irrelevant embedding the auxiliary constant term has zero stable orbital values.

The last two conditions use `TargetLevi.restrictsTo`, which requires a function given pointwise by the indicated constant term. `restrictsTo_iff` uses the restriction theorem on tests, uniqueness of the pointwise function and equality on the stable quotient. For the symmetry condition the action on each stable class is computed on a representative, and the subgroup consists precisely of actions coming from the specified symmetries. Thus `compatibleTests_iff` identifies the conditions with membership of the tuple of classes in `Diagram.simultaneous`.

`testFamilies` is the inverse image of this submodule. The class map `toFamily` has a linear section `chooseFamily` by choosing a linear splitting of each quotient of complex vector spaces. This is a noncanonical algebraic choice with no continuity assertion. Two families have the same image exactly when all their stable orbital values agree. It suffices to compare the strong rows at the elliptic indices by stable determination and injectivity of projection. Finally `familyQuotient` identifies the quotient by the joint stable kernel with the simultaneous submodule by the first isomorphism theorem. No transfer existence is assumed for these results.
