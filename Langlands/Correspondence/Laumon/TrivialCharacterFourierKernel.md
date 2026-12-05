# The Fourier kernel of the trivial character

The module `Langlands.Correspondence.Laumon.TrivialCharacterFourierKernel` shows that for the
trivial character `ψ = 1` the Artin–Schreier sheaves are constant and that the extended Fourier
kernel `B_K` of Laumon (1987), (2.3.2.1)(iii), printed p. 160, is pulled back from the source
projective line.

## Notation

`k` is a finite field, `ℓ ≠ char k` a prime and `Λ = ℚ̲̄_ℓ` the condensed coefficient ring object
`Profinite.padicAlgClRingObj ℓ`. `A` is the source affine line and `A'` the target affine line
(both `fourierLine k`), `D = ℙ¹_k` the source projective line (the scheme of
`fourierDualCompletion k`), `j₀ : A ↪ D` the standard chart `fourierDualChart k`, and
`c = fourierProjectionCompactification k` the compactification `A × A' ↪ D × A' ⟶ A'` of the
second projection. The scheme of `c` is the projective line `ℙ¹_{A'}` over `A'`, and its open
immersion is `c.i : A × A' ↪ D × A'`.

## Contents

- `nonempty_iso_regular_condensedArtinSchreierSheafOf_one`: for a scheme `X` over `k`, a function
  `f` on `X` and a coefficient ring object `Λ` in which the order of `k` is invertible, the
  Artin–Schreier sheaf `condensedArtinSchreierSheafOf Λ k X ψ f` of a character `ψ = 1` is
  isomorphic to the regular module `Λ_X`. The proof applies
  `condensedArtinSchreier_properties_of_projectors` with the projector identities
  `condensedArtinSchreierProjector_evaluation` and `condensedArtinSchreierProjector_products`. It
  gives `L_1(f) ⊗ L_1(f) ≅ L_1(f)` (from `1 · 1 = 1`) and `L_1(f) ⊗ L_1(f) ≅ Λ_X` (from
  `1⁻¹ = 1`), whence `Λ_X ≅ L_1(f)`. This is the argument of the private lemma
  `nonempty_iso_regular_artinSchreierOne` of
  `Langlands.Correspondence.Laumon.ArithmeticArtinSchreierVanishing` for the coordinate of the
  affine line, carried out for an arbitrary function.
- `isUnit_card_padicAlgClRingObj`: the order of `k` is a unit in the constant sections of
  `ℚ̲̄_ℓ`, as the image of a nonzero element of the field `ℚ̄_ℓ`.
- `condensedFourierCharacter_one`: the condensed character `condensedFourierCharacter k ℓ 1` is
  trivial.
- `arithmeticFourierKernelOneIso`: `arithmeticFourierKernel k ℓ 1 ≅ 𝟙`, an isomorphism of
  bounded constructible complexes on `A × A'`. The kernel is the Artin–Schreier sheaf of the
  standard pairing `xx'` placed in degree `0`. The isomorphism is the image in degree `0` of the
  inverse of the previous isomorphism, followed by the identification of the degree-`0` complex
  of the regular module with the unit (`DerivedCategory.singleFunctorObjUnitIso`). It is
  transported to bounded constructible complexes through the fully faithful inclusion.
- `fourierSourceLineProjection k`: the projection `q : D × A' ⟶ D`. It is the morphism
  `ℙ¹_{A'} ⟶ ℙ¹_k` of projective lines induced by the structure map `A' ⟶ Spec k`
  (`Scheme.overProjectiveLineMap (fourierLineStructure k)`), viewed as a morphism from the
  object of `c` over `Spec k`.
- `isPullback_fourierSourceLineProjection`: the square formed by `pr₁ : A × A' ⟶ A`,
  `c.i : A × A' ↪ D × A'`, `j₀ : A ↪ D` and `q` is Cartesian in schemes over `k`. It suffices to
  check this for the underlying schemes (`IsPullback.of_map_of_faithful` for the forgetful functor
  of `Over (Spec k)`). There `c.i` is the identification `A × A' ≅ 𝔸¹_{A'}`
  (`fourierPlaneIsoRelativeLine`) followed by the standard chart of `ℙ¹_{A'}`. The square is
  therefore the base change square of the standard chart `affineTraceChart_isPullback`, up to
  that identification, under which `pr₁` corresponds to the map `𝔸¹_{A'} ⟶ 𝔸¹_k`.
- `tensorRightIsoIdOfIsoUnit`: in a monoidal category, tensoring on the right with an object
  isomorphic to the unit is isomorphic to the identity functor.
- `fourierKernelZeroExtensionOneIso`: `fourierKernelZeroExtension k ℓ 1 ≅ j₀_! ⋙ q^*`, as functors
  of bounded constructible complexes on `A`. That is, `B_K = c.i_!(pr₁^*K ⊗ L_1(xx'))` is
  naturally isomorphic to `q^*(j₀_! K)`. The factor `L_1(xx')` is removed with
  `arithmeticFourierKernelOneIso` and `tensorRightIsoIdOfIsoUnit`. The resulting functor
  `c.i_! ∘ pr₁^*` is identified with `q^* ∘ j₀_!` by base change for extension by zero along the
  Cartesian square `isPullback_fourierSourceLineProjection`
  (`boundedConstructibleOpenImmersionLowerShriekBaseChangeIso'`).
