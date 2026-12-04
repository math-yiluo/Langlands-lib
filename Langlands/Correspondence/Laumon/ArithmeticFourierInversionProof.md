# Inversion of the arithmetic Fourier transform

Module `Langlands.Correspondence.Laumon.ArithmeticFourierInversionProof`, namespace
`Langlands.Henniart.Laumon`.

## The theorem

`arithmeticFourierInversion` proves `ArithmeticFourierInversionStatement`
(`Langlands/Correspondence/Laumon/FourierRealization.lean`), the inversion formula of Laumon
1987, Théorème (1.2.2.1) and Corollaire (1.2.2.3), pp. 141–143. Let `k` be a finite field, `ℓ` a
prime different from its characteristic and `ψ : k → ℚ̄_ℓ` a nontrivial additive character. On the
line `A = fourierLine k`, write `R = weilRealization k ℓ A`, `F` for the arithmetic transform
`boundedConstructibleArithmeticFourier k ℓ ψ`, `G = fourierTransform ψ` for the Weil transform,
`T = a^* ⋙ (− ⊗ ℚ̄_ℓ(−1))` with `a = fourierNegation k` (the map `x ↦ −x`), and
`T' = weilInversionTarget k ℓ`. The theorem gives two things:

1. an isomorphism of functors `F ⋙ F ≅ T` on bounded constructible complexes on `A`;
2. one isomorphism `ρ : T ⋙ R ≅ R ⋙ T'` such that, for every comparison
   `e : F ⋙ R ≅ R ⋙ G` and every Weil inversion `β : G ⋙ G ≅ T'`, some `α : F ⋙ F ≅ T`
   satisfies `isoWhiskerRight α R ≪≫ ρ = commIsoTwice e ≪≫ isoWhiskerLeft R β`.

## The proof

The proof is one term. It applies `arithmeticFourierInversionReduction`
([page](FourierInversionReduction.md)), the implication

`ArithmeticFourierWeilComparisonStatement → WeilRealizationFullyFaithfulStatement →
WeilRealizationTateTwistStatement → ArithmeticFourierInversionStatement`,

to the three Library theorems that prove its hypotheses:

- `arithmeticFourierWeilComparison` ([page](FourierWeilComparisonProof.md)): the arithmetic
  Fourier transform on the line commutes with Weil realization.
- `weilRealizationFullyFaithful` ([page](WeilRealizationFullyFaithfulProof.md)): Weil
  realization of bounded constructible complexes on a separated `k`-scheme of finite type is full
  and faithful.
- `weilRealizationTateTwist` ([page](WeilRealizationTateTwistProof.md)): Weil realization
  commutes with the Tate twists `(d)`, `d ∈ ℤ`.

The reduction takes `ρ` from the Tate-twist comparison for `d = −1` and from the compatibility of
realization with pullback along `x ↦ −x`. It obtains `α` as the preimage, under whiskering with
the fully faithful `R`, of `commIsoTwice e ≪≫ isoWhiskerLeft R β ≪≫ ρ⁻¹`. For the first item it
uses one comparison from `arithmeticFourierWeilComparison` and the Weil inversion formula
`AlgebraicGeometry.nonempty_iso_fourierTransform_comp_self` of weil-conjectures. So the
arithmetic inversion formula is the Weil inversion formula lifted along the fully faithful
realization. Laumon proves it instead by computing the composite kernel (1.2.2.1)–(1.2.2.3).

## Instances and axioms

Like `Langlands.Correspondence.Laumon.FourierRealization`, the module removes the instances
`CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`, so that every functor is the one in
the statement. In the pinned environment the theorem depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`.
