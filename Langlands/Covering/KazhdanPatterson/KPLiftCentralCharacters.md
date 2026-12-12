# Central characters in the unitary metaplectic lift

These are consequences of the hypotheses in
[`KPSquareIntegrableLiftExistenceStatement`](KPSquareIntegrableLiftExistenceStatement.md).
They prepare the local characters before any construction of a representation
of the cover. The cover arguments apply to any central cocycle with coefficients
of exponent dividing `n`.

## Projection and compatibility

For positive rank over a nonarchimedean local field, `kpCenterScalarProjection`
sends a central element `z` of the cover to the unique `a ∈ Fˣ` with projection
`a I`. This is the restriction of the projection followed by the inverse of
`JacquetLanglands.splitScalarCenter`. The identity
`scalar_kpCenterScalarProjection` and continuity for every topology given by
`LocalSplitData` follow from these two maps.

Write `s(aⁿ I)` for `scalarPowerLift σ n a` and assume
`ω̃(s(aⁿ I)) = ω(a)` for every `a`. Comparing to `a = 1` shows that `ω`
kills the `n`-th roots of unity. If `z` projects to `a I`, then `zⁿ` and
`s(aⁿ I)` have equal projection. Their quotient is central of exponent
dividing `n`. Thus `pow_pow_of_scalarPowerLift_compatibility` gives

\[
  \widetilde\omega(z)^{n^2}=\omega(a)^n.
\]

For `n ≠ 0` taking norms gives `norm_eq_one_of_scalarPowerLift_compatibility`
when `ω` is unitary.

## Smoothness and square-integrability

Suppose the rank is positive, `n` is nonzero in `F` and `ω` has open kernel.
The proof of `isOpen_ker_of_scalarPowerLift_compatibility` uses the openness
at one of the `n²`-power map on `Fˣ`. A sufficiently small central `z` lies
in the image of the local splitting and projects to `a^(n²) I` with `a` in
the kernel of `ω` and `a I` in the splitting subgroup. If `v` is the split
lift of `a I`, then `z = v^(n²)` by injectivity of projection on the splitting.
The same equal-projection argument gives `z = s(aⁿ I)ⁿ`. Hence `ω̃(z) = 1`.
This argument needs no continuity assumption on the cocycle section.

Finally `squareIntegrable_of_unitary_scalarCharacter` works on the linear side.
For an irreducible essentially square-integrable representation with unitary
scalar character `ω`, admissibility gives smoothness and the nonzero carrier
gives openness of the kernel of `ω`. Transporting `ω` along the scalar
isomorphism produces a `UnitaryCentralCharacter`. The theorem
`JacquetLanglands.IsEssentiallySquareIntegrable.isSquareIntegrable_of_unitaryCentralCharacter`
then removes the real determinant twist.
