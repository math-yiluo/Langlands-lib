# Vanishing cycles of constant families on proper smooth curves

The module `Langlands.Correspondence.Laumon.ProperCurveConstantFamilyVanishingCycles` proves that
the vanishing cycles of a complex pulled back from a proper smooth curve to a constant family
`Y ×_k Spec A` are zero, for a ring `A` mapping to the strict trait of a finite field, with the
projective line over a finite field as a special case.

## Source

SGA 4½, *Th. finitude*. The standing hypothesis of the whole exposé, stated in its opening
paragraph (printed p. 233), is that the base `S` is a noetherian scheme and the coefficient ring
`Λ₀` is a left noetherian ring annihilated by an integer invertible on `S`; it excludes, for
instance, `𝔽_p`-coefficients over a scheme of characteristic `p`. Corollaire 2.16 (printed
p. 243) takes the base `S` to be the spectrum of a field `k`: every scheme `Y` over `Spec k` is
then universally locally acyclic relative to every `K` in `D⁺(Y, Λ₀)`. For a constant family `X = Y ×_k S` over a trait `S`, local acyclicity of the
projection `X ⟶ S` relative to the pullback of `K` means that the specialization maps are isomorphisms, that is,
that the vanishing cycles are zero.

The theorems here are an `ℓ`-adic analogue for bounded constructible `ℚ̄_ℓ`-complexes, with `ℓ`
different from the characteristic of `k`, on a proper smooth integral curve `Y` of dimension at
most one, with vanishing cycles taken on the strict chart given by a map
`ι : A →+* endStrictRing κ` for a finite field `κ` with `char κ ≠ ℓ`. They are not deduced from Corollaire 2.16. They rest on
`isIso_chartSpecialization_of_properCurve_constantFamily` of
`Langlands.Correspondence.Laumon.ProperCurveConstantFamily`, which proves the invertibility of
specialization in this case by the argument of Lemme 2.15 (printed p. 243).

## Notation

`Λ` is a coefficient ring object, `κ` a field and `ι : A →+* endStrictRing κ` a map from a
commutative ring `A` to the strict trait of `κ`. For `f : X ⟶ Spec A` and a complex `B` on `X`,
`vanishingCycles Λ f B` is the third vertex of the chosen distinguished triangle on the
specialization map `nearbySpecialization Λ f B` of the strict chart of `f`
(`Langlands.Correspondence.Laumon.VanishingCycles`).

## Contents

- `isZero_vanishingCycles_iff`: `vanishingCycles Λ f B` is zero if and only if
  `nearbySpecialization Λ f B` is an isomorphism. This holds for the third vertex of any
  distinguished triangle (`Triangle.isZero₃_iff_isIso₁`).
- `isZero_vanishingCycles_iff_of_iso`: for an isomorphism `B ≅ B'` of complexes on `X`, the
  vanishing cycles of `B` are zero if and only if those of `B'` are. Both conditions are
  rewritten as invertibility of specialization, which depends only on the isomorphism class of
  the pulled-back complex on the strict chart (`isIso_chartSpecialization_iff_of_iso`).
- `isZero_vanishingCycles_of_properCurve_constantFamily`: let `k` be a field of prime
  characteristic `p`, `ℓ ≠ p` a prime, `κ` a finite field with `char κ ≠ ℓ`, and `Y` a scheme
  over `k` that is proper, smooth and integral, with topological Krull dimension at most one.
  Let `X`, with `g : X ⟶ Y` and `f : X ⟶ Spec A`, be the base change of `Y ⟶ Spec k` along a
  morphism `b : Spec A ⟶ Spec k`. Then for every bounded constructible `ℚ̄_ℓ`-complex `K` on `Y`
  and every `n : ℤ` the vanishing cycles of `(Lg^* K)[n]` are zero. Proof: the specialization map
  of the pullback of `K` along the strict chart projection followed by `g` is an isomorphism by
  `isIso_chartSpecialization_of_properCurve_constantFamily`. It remains one after the shift
  (`isIso_chartSpecialization_shift`). The pullback of `(Lg^* K)[n]` to the strict chart is
  identified with this shift by the commutation of derived pullback with shifts and with
  composition. The vanishing cycles are then zero by `isZero_vanishingCycles_iff`.
- `isZero_vanishingCycles_projectiveLine_constantFamily`: the case of the projective line. Let
  `k` be a finite field, `ℓ ≠ char k` a prime and `κ` a finite field with a `k`-algebra
  structure. Let `X` be the base change of `ℙ¹_k ⟶ Spec k` along the map
  `Spec (endRing κ) ⟶ Spec k` given by `k → κ → endRing κ`, with projections `g` and `f`. Then for
  every bounded constructible `ℚ̄_ℓ`-complex `K` on `ℙ¹_k` and every `n : ℤ`, the vanishing
  cycles of `(Lg^* K)[n]`, for the strict trait given by `endStrictRingHom κ`, are zero. The proof applies
  the previous theorem to `Y = fourierDualCompletion k`, whose scheme is `ℙ¹_k`. It uses that
  `ℙ¹_k` is proper, smooth and integral over `k` and has dimension at most one
  (`topologicalKrullDim_projectiveLine_le_one`), and that `char κ = char k ≠ ℓ`.
