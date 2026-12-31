# Compactness of the proper Levi quotients and separation

`rankOneFixed` proves `RankOneFixedStatement`. It first treats an arbitrary
`ProperFamily` for a group with one simple relative root over a number
field. If a source parabolic had full functorial range, both its inclusion
and the inclusion of its Levi would be isomorphisms. The image of the rational Levi points would then be the
whole rational subgroup, contradicting properness.

With one simple relative root, `exists_range_eq_comap_standardParabolic_empty_of_rankOne`
identifies the range of this proper parabolic with a conjugate of the
standard parabolic for the empty subset. The latter is minimal by
`standardParabolicEndpoints` and `genericMinimalParabolic`, and conjugacy
preserves minimality.

The root presentation supplies a cocharacter defining the parabolic.
By `IsRationalLeviSubgroup.isMaximalSplitTorus_splitComponent_of_dynamicMinimalParabolic`
the split component of its Levi is maximal split in the ambient group.
It remains maximal split in the Levi, where it is central by definition.
Apply `AdelicSiegelFactors.centralSplitCompactQuotient` and use the
homeomorphism from the norm-one quotient to obtain compactness of the
canonical quotient. Now `canonicalDiscreteTraceClass_of_compact` gives
each estimate required by `fixedSeparation`. The result applies with any
provided `ProperInputs` by proof irrelevance. The finite enumerations
agree because `Fintype` structures are unique.

For \(GL_2\) over any number field, the diagonal cocharacter of weights \(0,-1\) is generic.
`simpleRelativeRoots_diagonalTorus` gives precisely the one adjacent
character. Use `uniformSeparation` to obtain the ordinary and pinned
families with common sources. The preceding argument applies to each
family, independently of the conditional trace estimates in the uniform
construction.
