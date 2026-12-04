# The natural kernel identification of the local Fourier charts: proof

Module `Langlands.Correspondence.Laumon.LocalFourierKernelIdentificationProof`. The theorem
`localFourierKernelIdentification` proves `LocalFourierKernelIdentificationStatement`
(module `Langlands.Correspondence.Laumon.LocalFourierKernelIdentificationStatement`) in
universe `u`. For every finite field `k`, prime `ℓ ≠ char k`, additive character `ψ` and local
Fourier phase `φ` it constructs an element of `LocalFourierKernelIdentification ℓ ψ φ`. That is
a natural isomorphism, in the bounded constructible complex `K` on `A = 𝔸¹_k`, from the pullback
along `localFourierGlobalChartMap k φ` of the shifted global kernel
`localFourierGlobalKernelFunctor ℓ ψ φ` to the shift by `[2]` of the local kernel
`localFourierTraitKernel ℓ ψ φ` of the source restriction `localFourierSourceRestriction ℓ φ`
shifted by `[-1]`.

This is the identification of kernels in Laumon (1987), Lemme (2.4.2.1), printed p. 162. The
proof follows the computation in the statement's Markdown. The preimage of `A × A'` in
`T ×_k T'` is the domain `U_φ` of the phase, and extension by zero commutes with pullback along
the resulting cartesian squares. For an infinite source, `U_φ` lies over the punctured trait `η`.
Pullback and the local kernel functor commute with the shifts. The proof below is the Lean
construction of this computation.

Notation: `D = ℙ¹_k ⊇ A` and `D' ⊇ A'` are the source and target lines.
`jA : A × A' ↪ D × A'` is the open immersion `(fourierProjectionCompactification k).i`, and
`jC : D × A' ↪ D × D'` is `(fourierCompletionChart k).left`. `T ×_k T'` is
`localFourierProduct k`, and `w₀ : T × η' ↪ T ×_k T'` is the open over the punctured trait `η'`
at `∞'`.

## Cartesian squares

- `isPullback_puncturedEndToLine_infinity`: in the trait at `∞'`, the punctured trait `η'`
  is the inverse image of `A' ⊆ D'` by the infinity-end pullback square applied to the target line.
- `targetPuncturedLift h hh`: let `h : T ×_k T' → D × D'` lie over the trait at `∞'`, i.e.
  `h ≫ infiniteFourierProjection k = localFourierChart k ≫ infiniteFourierTargetTrait k`. On
  `T × η'`, `h` lifts to `T × η' → D × A'`, by the cartesian square of `D × A' ↪ D × D'` over
  `A' ↪ D'` (`Scheme.isPullback_overProjectiveLineMap`). `isPullback_targetPuncturedLift`
  proves that the square formed by the lift, `w₀`, `jC` and `h` is cartesian. The proof pastes
  that square with the one at `∞'`.
- `comp_jA_eq_targetPuncturedLift`: a morphism to `A × A'` whose coordinates agree with those of
  `h`, followed by `jA`, equals the lift precomposed with the corresponding morphism to
  `T × η'`. The proof checks the two coordinates of `D × D'` (`ProjectiveSpace.isPullback_map`)
  and then those of `D × A'`. It uses `fourierKernelCharts_comp_sourceProjection` and `fourierPlaneCompletion_proj`, which give the
  composite `jA ≫ jC` followed by the two projections.
- `zeroInfinityGlobalMap k` and `infinityInfinityGlobalMap k` are the maps of charts of
  `(0,∞')` and `(∞,∞')` followed by the projection to `D × D'`. They lie over the trait at
  `∞'` (`…_target`) and over the source trait at `0`, resp. `∞` (`…_projective`).
- `planeMap_zeroInfinity_comp_jA`: for `(0,∞')`, `U_φ = T × η'`, and the lift equals
  the plane map `U_φ → A × A'` followed by `jA`.
- `isPullback_planeMap_infinityInfinity`: for `(∞,∞')`, the open `U_φ = η × η'` is the inverse
  image of `A × A'` in `T × η'`. The proof pastes the cartesian square of `η ⊆ T` over `A ⊆ D`
  (`isPullback_puncturedEndToLine_infinity`) with the source square
  `isPullback_fourierProjectionCompactification_source`.
- For `(∞,0')` the Library's `isPullback_localFourierInfinityZeroPlaneMap` (module
  `Langlands.Correspondence.Laumon.LocalFourierInfinityZeroGeometry`) gives the cartesian
  square of the plane map, `jA` and the map of charts.

## General natural isomorphisms

All functors are on derived categories of pro-étale `Λ`-module sheaves: `L(f)^*` is the derived
pullback and `D(j)_!` the extension by zero along an open immersion.

- `derivedOpenExtensionRestrictionIso`: `D(j)_! ⋙ L(s ≫ j)^* ≅ L(s)^*`. This uses
  `leftDerivedUpperStarCompOfEq` and the inverse of the unit of the adjunction
  `derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction'`, which is an isomorphism.
- `derivedOpenExtensionCompIso`: `D(a)_! ⋙ D(b)_! ≅ D(a ≫ b)_!`. This is the conjugate
  (`conjugateIsoEquiv`) of the composition isomorphism `leftDerivedUpperStarComp` of the right
  adjoints.
- Base change along a cartesian square is
  `CondensedRing.derivedOpenExtensionPullbackIso` (module
  `Langlands.Correspondence.Laumon.CondensedDerivedPullbackComparisons`):
  `L(g')^* ⋙ D(j')_! ≅ D(j)_! ⋙ L(g)^*`.
- `pullbackTensorExtensionCommShift`: pullback, followed by tensor product with a fixed complex
  (`DerivedCategory.commShiftTensorRight`) and extension by zero, commutes with the shifts.
- `shiftNegOneTwoIso`: for a functor `T` commuting with the shifts,
  `[-1] ⋙ T ⋙ [2] ≅ T ⋙ [1]`. It combines `T.commShiftIso (-1)` with `shiftFunctorAdd'`.

## Assembly

- `localFourierKernelCoreIso` takes two inputs:
  - an identification `eE : E ⋙ L(h)^* ≅ L(q)^* ⋙ D(j_φ)_!` of the pulled-back extension by
    zero, where `q = φ.planeMap k` and `j_φ = φ.inclusion k`;
  - an identification `eR : L(q ≫ pr)^* ≅ R ⋙ L(j_φ ≫ src)^*` of the pulled-back source
    coordinate, where `pr` is the first projection of the plane and `src` the source projection
    of `T ×_k T'`.

  From these it builds
  `L(pr)^* ⋙ (– ⊗ 𝓛ψ) ⋙ E ⋙ L(h)^* ≅ R ⋙ localFourierTraitKernel ℓ ψ φ`. The middle step is the
  monoidality of `L(q)^*` (`Functor.Monoidal.commTensorRight`), which pulls the Artin–Schreier
  factor `arithmeticFourierKernel k ℓ ψ` back to `U_φ`.
- `localFourierKernelShiftIso` turns such an identification of unshifted kernels into the
  shifted form required by `LocalFourierKernelIdentification`. It uses
  `leftDerivedUpperStarComp`, the commutation of `L(g ≫ p)^*` with `[1]`, and
  `shiftNegOneTwoIso` for the local kernel functor.
- `fourierKernelZeroExtensionCompatibility` and `extendedFourierKernelCompatibility` express the
  kernels `B_K` (`fourierKernelZeroExtension`) and `B̄_K` (`extendedFourierKernel`), followed by
  the inclusion of bounded constructible complexes, as ambient composites:
  - `B_K` is `L(pr)^* ⋙ (– ⊗ 𝓛ψ) ⋙ D(jA)_!`;
  - `B̄_K` is the same composite followed by `D(jC)_!`.

  These come from the Library's compatibilities `boundedConstructibleUpperStarCompatibility`,
  `boundedConstructibleOpenImmersionLowerShriekCompatibility` and the monoidality of the
  inclusion.

The three phases:

- `(0,∞')`: `localFourierZeroInfinityExtensionIso` is the base change along
  `isPullback_targetPuncturedLift`, followed by `derivedOpenExtensionRestrictionIso` with
  `planeMap_zeroInfinity_comp_jA`. Here `j_φ = w₀`. `localFourierZeroInfinitySourceIso` is
  `leftDerivedUpperStarCompOfEq` for `zeroInfinity_planeMap_fst`: the source coordinate of the
  plane map is the chart `T → A` of the source trait.
- `(∞,0')`: the extension iso is the base change along
  `isPullback_localFourierInfinityZeroPlaneMap`.
- `(∞,∞')`: `localFourierInfinityInfinityExtensionIso` is made of three steps:
  - the base change along `isPullback_targetPuncturedLift`;
  - the base change along `isPullback_planeMap_infinityInfinity`;
  - `derivedOpenExtensionCompIso` for `η × η' ↪ T × η' ↪ T ×_k T'`.
- Infinite source `(∞,0')` and `(∞,∞')`: `localFourierInfiniteSourceIso` factors the source
  coordinate of the plane map through the punctured source trait, `r : U_φ → η`. It then removes
  the extension by zero `η ↪ T` of the source restriction with
  `derivedOpenExtensionRestrictionIso`.

The three phases give `localFourierZeroInfinityKernelIdentification`,
`localFourierInfinityZeroKernelIdentification` and
`localFourierInfinityInfinityKernelIdentification`. Each applies `localFourierKernelShiftIso` to
the kernel functor of `localFourierGlobalKernelFunctor ℓ ψ φ`, the target-trait projection, the
map of charts and the source restriction. `localFourierKernelIdentification` proves the
statement by cases on `φ`.

## Lean notes

The module repeats the three attribute lines of `Langlands.Correspondence.Laumon.LocalFourierComparison`
that select the derived-category instances, so the types agree with those of the statement.
Inside the identification section, the extensions by zero along `jA` and `jC` are elaborated at
the native types of the open immersions (local notations `EA`, `EC`). The local instance
`isOpenImmersion_fourierCompletionChart'` restates the open-immersion instance of `jC` between
`ℙ¹_{A'}` and `ℙ¹_{D'}`. Both are needed because the schemes in the expected types are only
definitionally equal to the native ones, and instance resolution does not unfold them.
