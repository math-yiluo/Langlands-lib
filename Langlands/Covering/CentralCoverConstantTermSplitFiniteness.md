# Split-component finiteness of covering constant terms

`CoverPositiveLeviTranslationsStatement` gives finite-dimensionality under all lifts of the positive split component when a smooth covering function has a cofinite Levi central annihilator for its left increments.

Write a projected positive point in split torus coordinates and use the real logarithms of those coordinates to construct a curve through the point. Its infinite Levi image is central because the time-one image commutes with the Levi. The continuous positive torus lift gives a curve on the covering. Left translation along the curve preserves the finite Levi center orbit. An arbitrary lift differs from the time-one lift by a kernel element. The finite sum of kernel translates of the orbit therefore contains all the translates in the statement.

`coverConstantTermSplitComponentFiniteness` proves `CoverConstantTermSplitComponentFinitenessStatement` for the actual covering constant term. The rational points of the target radical lie in the source parabolic. Rational Levi decomposition and compatibility of the rational and unipotent lifts give the invariance required for the quotient integral. The compact quotient constant term has one cofinite Levi annihilator for all left increments, so the positive split-component argument applies.
