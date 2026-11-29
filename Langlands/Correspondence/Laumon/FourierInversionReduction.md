# Arithmetic Fourier inversion from the Weil inversion formula

`ArithmeticFourierInversionReduction` is the implication

`ArithmeticFourierWeilComparisonStatement → WeilRealizationFullyFaithfulStatement →
WeilRealizationTateTwistStatement → ArithmeticFourierInversionStatement`,

at the universe of the fields. The theorem `arithmeticFourierInversionReduction` proves it. The
inversion formula for the Weil Fourier transform on the affine line is weil-conjectures' proved
`AlgebraicGeometry.nonempty_iso_fourierTransform_comp_self`: for `ψ ≠ 1`,
`fourierTransform ψ ⋙ fourierTransform ψ ≅ weilInversionTarget k ℓ`. The arithmetic statement
(Laumon 1987, Théorème (1.2.2.1) and Corollaire (1.2.2.3), pp. 141–143) is obtained from it by
lifting along the fully faithful Weil realization.

Throughout, `R = weilRealization k ℓ A` on the line `A = fourierLine k`, `F` is the arithmetic
transform `boundedConstructibleArithmeticFourier k ℓ ψ`, `G = fourierTransform ψ`,
`T = a^* ⋙ (− ⊗ ℚ̄_ℓ(−1))` with `a = fourierNegation k`, and `T' = weilInversionTarget k ℓ`,
the functor `(−1) ⋙ [−2] ⋙ a^* ⋙ [1] ⋙ [1]` on Weil complexes.

## The comparison of the reflection-and-twist functor

`shiftConjugationIso u` is the isomorphism `u ≅ [−2] ⋙ u ⋙ [1] ⋙ [1]` for any functor `u`
commuting with the shift by `ℤ`. It is the composite of the unitor, the inverse of
`shiftFunctorCompIsoId D (−2) 2`, the inverse of `u.commShiftIso (−2)` and
`shiftFunctorAdd' D 1 1 2`.

`reflectionTwistRealizationIso k ℓ t` is the comparison `ρ : T ⋙ R ≅ R ⋙ T'` built from a
comparison `t : (− ⊗ ℚ̄_ℓ(−1)) ⋙ R ≅ R ⋙ WeilComplex.tateTwist k ℓ A (−1)` of the Tate twists
`(−1)`. Up to associators it is the composite

`(a^* ⋙ (−1)) ⋙ R ≅ a^* ⋙ R ⋙ (−1) ≅ R ⋙ a^* ⋙ (−1) ≅ R ⋙ (−1) ⋙ a^* ≅ R ⋙ T'`

of `t`, of the inverse of `finiteBaseNativeDescentUpperStarNatIso (affineLine.neg k)`
(realization commutes with `a^*`, proved in
`Langlands.Correspondence.Laumon.WeilRealizationPullback`), of the inverse of
`WeilComplex.tateTwistCompUpperStarIso (affineLine.neg k) (−1)`, and of
`shiftConjugationIso (WeilComplex.upperStar (affineLine.neg k))` after the Weil twist. The last
step removes the shift `[−2]` and the shifts `[1][1]` of `T'`, so the arithmetic side `T` carries
no shift. The arithmetic pullback
`boundedConstructibleUpperStar (fourierNegation k)` and weil-conjectures'
`WeilComplex.finiteBaseTracePullback (affineLine.neg k)` are definitionally equal, so the
pullback comparison applies directly.

## Proof of the reduction

Fix `k`, `ℓ` and `ψ ≠ 1`. `WeilRealizationTateTwistStatement` for `A` and `d = −1` gives `t`,
and `ρ = reflectionTwistRealizationIso k ℓ t`. `WeilRealizationFullyFaithfulStatement` for `A`
makes `R` fully faithful. Then whiskering on the right with `R` is fully faithful on functor
categories (`Functor.FullyFaithful.whiskeringRight`).

For a comparison `e : F ⋙ R ≅ R ⋙ G` and a Weil inversion `β : G ⋙ G ≅ T'`, the arithmetic
inversion `α : F ⋙ F ≅ T` is the preimage under this whiskering of

`commIsoTwice e ≪≫ isoWhiskerLeft R β ≪≫ ρ.symm : (F ⋙ F) ⋙ R ≅ T ⋙ R`.

Since `isoWhiskerRight α R` is the image of `α` under the whiskering, it equals this composite,
and composing with `ρ` gives the required equality
`isoWhiskerRight α R ≪≫ ρ = commIsoTwice e ≪≫ isoWhiskerLeft R β`. This is the second clause of
the target, with the single `ρ` above for all `e` and `β`.

For the first clause, `ArithmeticFourierWeilComparisonStatement` supplies one comparison `e₀`
(its shift and zero-extension parts are not used). `nonempty_iso_fourierTransform_comp_self`
supplies one Weil inversion `β₀`. The lift of `(e₀, β₀)` is an isomorphism `F ⋙ F ≅ T`.

## Instances and axioms

The module removes the instances `CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`, as
`Langlands.Correspondence.Laumon.FourierRealization` does, so that every functor is the one in
the target statement. `#print axioms arithmeticFourierInversionReduction` in the pinned
environment reports only `propext`, `Classical.choice` and `Quot.sound`.
