# The fibres of the arithmetic Fourier transform at rational points

`Langlands.Henniart.Laumon.arithmeticFourierFibre` proves `ArithmeticFourierFibreStatement`
of [the arithmetic Fourier transform](FourierRealization.md). Fix a finite field `k`, a prime
`ℓ ≠ char k`, a character `ψ : k → ℚ̄_ℓ` and a rational point `a ∈ k` of `A' = 𝔸¹_k`. Write
`FTψ = pr^* ⋙ (− ⊗ Lψ(xx')) ⋙ Rpr'_! ⋙ [1]` (`boundedConstructibleArithmeticFourier`), with
`Rpr'_!` the compactly supported direct image for `fourierProjectionCompactification k`, and
`L_a = fourierFibreKernel k ℓ ψ a`, the pullback of the kernel `Lψ(xx')` along `x ↦ (x, a)`. The
three parts of the statement are proved separately.

## (2) The fibre kernel is `Lψ(a x)`

`nonempty_fourierFibreKernel_obj_iso` gives `L_a ≅ Lψ(a x)` placed in degree `0`.

- `fibreInclusionHom_appTop_stdPairing`: the pairing `x x'` (`AffineSpace.stdPairing`) pulled back
  along `x ↦ (x, a)` is `linearFunction k a`, the function `a x`. The two coordinates of
  `x ↦ (x, a)` are `x` and the constant `a`, read off from `pullback.lift_fst`,
  `pullback.lift_snd` and `AffineSpace.homOfVector_appTop_coord`.
- The kernel `arithmeticFourierKernel k ℓ ψ` is the Artin–Schreier sheaf of the pairing in degree
  `0`. Weil-conjectures' `nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback` identifies its
  derived pullback along a morphism over `k` with the Artin–Schreier sheaf of the pulled-back
  function, here `a x`.

## (3) The fibre kernel at the origin is the unit

`nonempty_fourierFibreKernel_zero_iso` gives `L_0 ≅ 𝟙_`. By part (2) and
`linearFunction_zero`, `L_0` is the Artin–Schreier sheaf of the zero function in degree `0`. That
sheaf is the unit by `condensedArtinSchreierSheafOfZeroIso` of
[the Artin–Schreier sheaf of the zero function](ArtinSchreierZero.md), the rigidification of
Laumon (1.1.3.1), p. 139. Its hypothesis that `card k` is invertible in the global sections of
`ℚ̲̄_ℓ` is `isUnit_card_condensed`: `card k = p^n` and `p` is a unit by `isUnit_ringChar_condensed`.
The complex in degree `0` of the unit is the unit (weil-conjectures'
`DerivedCategory.singleFunctorObjUnitIso`). The iso lifts to bounded constructible complexes by
full faithfulness of the inclusion (`ObjectProperty.fullyFaithfulι`).

## (1) The fibre formula

`fourierFibreIso` is the natural isomorphism

`FTψ ⋙ a^* ≅ (− ⊗ L_a) ⋙ RΓ_c(A_k̄, −) ⋙ [1]`,

where `RΓ_c(A_k̄, −)` is `fourierLineCompactCohomology k ℓ`. It is the composite of three
isomorphisms.

1. Pullback along `a` commutes with the shift `[1]`: weil-conjectures' `CommShift` structure on
   `boundedConstructibleUpperStar`.
2. `fourierFibreBaseChangeIso`: `Rpr'_! ⋙ a^* ≅ i_a^* ⋙ RΓ_c(A_k̄, −)` for `i_a : x ↦ (x, a)`.
   - `isPullback_fibreInclusionHom` and `isPullback_fourierFibreInclusion`: the square with sides
     `i_a`, `A → Spec k`, `pr'` and `a` is cartesian. It is the base change along `a` of the
     cartesian square defining `A × A'`, since `a` is a section of `A' → Spec k`
     (`IsPullback.of_right`, `IsPullback.of_horiz_isIso`), and it transfers to `Over (Spec k)` by
     `IsPullback.of_map` along the forgetful functor.
   - `fourierFibreBaseChangePastingIso`: for this square, weil-conjectures' compact-support
     base-change morphism `boundedConstructibleLowerShriekOfCompactificationBaseChangePasting` is an
     isomorphism by `isIso_boundedConstructibleLowerShriekOfCompactificationBaseChangePasting_padicAlgCl`.
     The pasting consists of proper base change for the compactification and base change for
     extension by zero. Its target is the compactly supported direct image along `A → Spec k`
     for the base-changed compactification.
   - `fourierFibreCompactificationIso`: that direct image is isomorphic to the one for the
     compactification `affineTraceLineCompactification (Spec k)`, `A ⊂ ℙ¹_k`, by weil-conjectures'
     `boundedConstructibleLowerShriekOfCompactificationIso_padicAlgCl` (independence of the
     compactification).
3. `fourierFibreProjectionIso`: `pr^* ⋙ (− ⊗ Lψ(xx')) ⋙ i_a^* ≅ (− ⊗ L_a)`. Pullback along `i_a` is
   monoidal, so it carries `− ⊗ Lψ(xx')` to `− ⊗ L_a` (`Functor.Monoidal.commTensorRight`).
   Then `i_a^* ∘ pr^* ≅ (pr ∘ i_a)^* = id^*` by `boundedConstructibleUpperStarComp`,
   `fourierFibreInclusion_comp_fourierFirstProjection` and `boundedConstructibleUpperStarId`.

The statement's three components are `⟨fourierFibreIso k ℓ ψ a⟩`,
`nonempty_fourierFibreKernel_obj_iso k ℓ ψ a` and `nonempty_fourierFibreKernel_zero_iso k ℓ ψ`.
In the proof of Proposition (1.2.2.2), p. 142, Laumon computes the fibre at the origin of
`Rpr'_! Lψ(xx')` by proper base change, the kernel being trivial on `E × {0}`. He proves
(1.2.2.9), p. 144, the compatibility of the transform with base change, by proper base change as
well. The proof here applies proper base change along the rational point `a`, in weil-conjectures'
form for a chosen compactification, and the rigidification (1.1.3.1), p. 139.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), 131–210, `laumon-1987-fourier-weil`: Exemple (1.1.3),
  (1.1.3.1), p. 139; Définition (1.2.1.1), p. 141; Proposition (1.2.2.2) and its proof, p. 142;
  Proposition (1.2.2.9) and its proof, p. 144.

## External declarations and their axioms

Every declaration of this module, and `arithmeticFourierFibre` in particular, depends only on
`propext`, `Classical.choice` and `Quot.sound`. This was checked with `#print axioms` in the
pinned environment, as were the weil-conjectures results the proof uses:
`nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback`,
`isIso_boundedConstructibleLowerShriekOfCompactificationBaseChangePasting_padicAlgCl`,
`boundedConstructibleLowerShriekOfCompactificationIso_padicAlgCl`,
`condensedArtinSchreierProjector_evaluation` and `DerivedCategory.singleFunctorObjUnitIso`.

As in `Langlands.Correspondence.Laumon.FourierRealization`, the file removes two global
weil-conjectures instances with `attribute [-instance]`: `CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`. With them removed, the instances
found are the ones the imported operations are stated with.
