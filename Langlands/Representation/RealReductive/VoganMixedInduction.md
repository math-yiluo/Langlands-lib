# Exact coinduction through an inverse image and derived induction in stages

Given a real parabolic `P` of the Levi of `Q`, `Q.mixedMap P` includes the
inverse image pair directly into the ambient pair. `derived_mixed_iff` proves
that each derived right adjoint value along this map is characterized by
ordinary coinduction into `Q.parabolicPair` followed by the same degree of
derived coinduction along `Q.standardMap`. This holds with coefficients in
`max u v w` and arbitrary output universe. `isStandardInduction_iff_mixed`
specializes the characterization to degree `Q.degree` when the first step
realizes the determinant-twisted input of standard induction.

The comparison uses exactness of the first step. Restrict both complexes
along the sections from the Levi and its real parabolic. The restricted
counits are real parabolic counits by `realAdjoint_of_mixed`, so real
parabolic exactness gives exactness in every positive degree where the
coefficient complex is exact throughout the positive degrees. Restriction
has left all differentials unchanged.

Starting with an injective resolution, take right adjoints termwise twice.
The first resulting complex computes the given ordinary coinduction in
degree zero and is exact in positive degrees. Thus `coinductionDegreeZero`
identifies the cohomology module of the second complex as a common value of
both derived constructions. Uniqueness transports the comparison to any
specified output module.
