# Proof of exponential naturality

`exponentialNaturality` proves `ExponentialNaturalityStatement` by restriction
of representations, transport by the inner automorphism, and monotonicity of
the two entries of the prime bound.

For $i:H\to G$, `restrictDifferential` rewrites the differential of a
restricted representation by applying `tangentMatrix_restrict` to the actual
point over the dual numbers. This gives `IsTopNilpotent.map` by specializing
the original power limit to each restricted representation. Applying the
same rewrite to the series and using `rationalMatrix_restrict` for its sum
gives `IsLieExponential.map`. Neither step interchanges a limit with a
nonlinear operation.

For the inner automorphism defined by a base section $a$, the proof identifies
its differential with the adjoint action using `Lie.targetMapLinear_innerIso`.
The constant section on the self-coefficient test agrees with the
`AffineWeil.sectionsCoeffEquiv` image because the base algebra map induces
the identity on the spectrum. `comp_innerIso_hom` and `constantPoint_self`
then give $aga^{-1}$ on rational points.

Finally `WaldspurgerGroupBound.of_closedSubgroup` composes each split torus
embedding with the base change of the closed subgroup inclusion. This keeps
the totient test unchanged. The target Lie algebra is finite-dimensional and
`Lie.targetMapLinear_injective` gives the inequality of dimensions. Multiplying
by the same ramification index and adding one yields the dimension bound.
