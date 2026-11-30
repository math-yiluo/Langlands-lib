# The arithmetic composite Fourier kernel from the cohomology of the affine line

This module proves `ArithmeticFourierKernelCohomologyReductionStatement` of the module
`AffineLineCompactCohomology` (theorem `arithmeticFourierKernelCohomologyReduction`, through
`arithmeticFourierKernelCohomology_of`). The statement says that two facts imply
`ArithmeticFourierKernelCohomologyStatement` of the module `FourierRealization`. The facts are
the vanishing `RΓ_c(A_k̄, Lψ(x)) = 0` for `ψ ≠ 1`
(`ArtinSchreierLineCompactCohomologyVanishingStatement`, called (V) below) and
`RΓ_c(A_k̄, Λ) ≅ Λ(-1)[-2]` (`AffineLineCompactCohomologyStatement`, called (T) below). The
conclusion is
`Rp₁₃!(p₁₂^* Lψ(xx') ⊗ p₂₃^* Lψ(x'x'')) ≅ σ_* Λ(-1)[-2]`, with `σ : x ↦ (x, -x)` the
antidiagonal. The argument is Laumon's in the proof of Proposition (1.2.2.2), pp. 142–143, for
`E = A`. It follows the same steps as weil-conjectures' Weil-complex proof
`nonempty_iso_kernelConvolution_fourierKernel`, carried out with the bounded constructible
arithmetic operations. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

Notation: `k` is a finite field, `ℓ ≠ char k` a prime, `Λ = Profinite.padicAlgClRingObj ℓ`,
`ψ ≠ 1` an additive character and `S = Spec k`. The lower shrieks are weil-conjectures'
`boundedConstructibleLowerShriek` for the compactifications chosen by Nagata's theorem, as in the
target statement.

## Artin–Schreier objects

- `nontrivial_globalSections` and `condensedFourierCharacter_ne_one` (both private to the
  module): the global sections of `Λ` form a nontrivial ring, so
  `condensedFourierCharacter k ℓ ψ ≠ 1` for `ψ ≠ 1`. The constant section map is a ring map out
  of a field, hence injective. The private character check takes `ψ` implicitly; it is a
  module-local copy of the Library theorem `condensedFourierCharacter_ne_one` of the module
  `ArithmeticFourierTwistedCompact`, which this module does not import.
- `isLocallyFree_artinSchreier` (private): `Lψ(g) = condensedArtinSchreierSheafOf … g` is locally
  free, by the local rank-one model in weil-conjectures'
  `condensedArtinSchreierSheafOf_lisse_tensor_inv`.
- **`bcArtinSchreier ℓ Y hψ g`** is `Lψ(g)` in degree `0` as an object of `Dᵇc(Y)⟦Λ⟧`, for a
  separated `k`-scheme `Y` of finite type and `g ∈ Γ(Y, 𝒪_Y)`. It is bounded constructible
  because it is locally free.
- `nonempty_bcUpperStar_bcArtinSchreier`: `g^* Lψ(f) ≅ Lψ(g^* f)`, from weil-conjectures'
  `nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback`.
- `nonempty_bcArtinSchreier_tensor`: `Lψ(f) ⊗ Lψ(g) ≅ Lψ(f + g)`. A locally free module is flat,
  so the derived tensor of the degree-`0` objects is the degree-`0` tensor
  (`IsLocallyFree.singleFunctorTensorObjIso`). The tensor addition clause of
  `condensedArtinSchreierSheafOf_lisse_tensor_inv` then applies.
- `nonempty_bcArtinSchreier_zero`: `Lψ(0) ≅ Λ(0)[0]`, the unit
  (`boundedConstructibleTateTwist ℓ Y 0 0`). The tensor addition and inverse clauses give
  `Lψ(0) ≅ Lψ(0) ⊗ Lψ(0) ≅ Λ`.
- `nonempty_bcArtinSchreier_congr`: equal functions give isomorphic objects.

## The two inputs for the chosen compactification

(V) and (T) are stated for the ambient pushforward with `affineTraceLineCompactification`. The
compactification comparison `boundedConstructibleLowerShriekOfCompactificationIso_padicAlgCl` and
the ambient compatibility `boundedConstructibleLowerShriekOfCompactificationCompatibility`
transport them to the bounded constructible lower shriek along
`fourierLineStructure k : A ⟶ Spec k`:

- `isZero_bcLowerShriek_artinSchreier_line`: `Rf_! Lψ(x) = 0`, using (V). A zero object is
  detected after the fully faithful inclusion `Dᵇc ⟶ D`.
- `nonempty_bcLowerShriek_unit_line`: `Rf_! Λ ≅ Λ(-1)[-2]` on `Spec k`, using (T).

## Geometry and base change

- `isPullback_over` (private): a cartesian square of the underlying schemes is cartesian in `Over S`.
- `isPullback_mul_unit` (private): suppose `(π, t) : Y ≅ U ×_S 𝔸¹_S` and `a` is a unit on `U`. Then
  `(π, (π^* a) t)` is again such an isomorphism. The proof builds the scaling automorphisms of `Y`
  for `a` and its inverse and checks that they are mutually inverse.
- `overPullback π g`, with `overPullbackFst` and `overPullbackSnd`: the fibre product
  `Y ×_X X'` of the underlying schemes, as an object over `S` through `X'`. It is cartesian
  (`isPullback_overPullback`) and inherits finite type, quasi-compactness and separatedness.
- `nonempty_bcUpperStar_bcLowerShriek`: compact-support base change
  `g^* Rf_! ≅ Rf'_! g'^*`. This is weil-conjectures'
  `isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl`.

## The delta kernel

Let `π : Y ⟶ X` be a trivial line bundle with fibre coordinate `s`
(`IsPullback π.left s X.hom (𝔸¹ ↘ S)`). Let `h : X ⟶ 𝔸¹` be a function with zero locus
`i : Z ⟶ X` (`IsPullback Z.hom i.left 0 h`). Write `deltaFunction π s h = π^* h · s`.

- `deltaOpen h` and `deltaOpenι h`: the basic open set `h ≠ 0` and its inclusion `j`. The
  inclusion is quasi-compact because `X` is noetherian.
- `isZero_bcUpperStar_deltaOpen`: `j^* Rπ_! Lψ(π^* h · s) = 0`, using (V). Base change along `j`
  turns it into `Rπ_U! Lψ((π_U^* a) t)`, where `a` is the unit `h|_U` and `t` the fibre
  coordinate on `Y_U`. By `isPullback_mul_unit`, `(π_U, (π_U^* a) t)` presents `Y_U` as the base
  change of `𝔸¹ ⟶ S` along `U ⟶ S`. So base change identifies the object with the pullback to
  `U` of `Rf_! Lψ(x) = 0`.
- `nonempty_bcUpperStar_deltaClosed`: `i^* Rπ_! Lψ(π^* h · s) ≅ Λ(-1)[-2]` on `Z`, using (T).
  Base change along `i` gives `Rπ_Z! Lψ(0)`, because `i^* h = 0`. `Lψ(0)` is the unit, which is
  the pullback of the unit of `𝔸¹`. Base change along `Z ⟶ S`, then (T) and the pullback of Tate
  twists (`boundedConstructibleUpperStarTateTwistIso`), give `Λ_Z(-1)[-2]`.
- **`nonempty_bcLowerShriek_delta`**: `Rπ_! Lψ(π^* h · s) ≅ i_* Λ(-1)[-2]`, given (V) and (T).
  The ranges of `i` and `j` are complementary (`range_eq_compl_basicOpen_of_isPullback`). The
  restriction to `j` vanishes, so the adjunction unit `C ⟶ Ri_* Li^* C` of the ambient complex
  is an isomorphism (`isIso_derivedUpperStarLowerStarAdjunction_unit_app_of_isZero`). Through
  the fully faithful inclusion this gives `C ≅ i_* i^* C` in `Dᵇc`. The closed part then
  identifies `i^* C`.

## The composite kernel

- `planePairing k` is the function `x x'` on `A × A'`.
  `nonempty_arithmeticFourierKernel_iso` identifies `arithmeticFourierKernel k ℓ ψ` with
  `Lψ(x x')`: the standard pairing for `PUnit` is the single product `x x'`.
- `planePairing_add`: on the triple product with points `(x, x', x'')`,
  `p₁₂^*(x x') + p₂₃^*(x x') = p₁₃^*(x + x'') · x'`.
- **`arithmeticFourierKernelCohomology_of`**: pulling back the kernels
  (`nonempty_bcUpperStar_bcArtinSchreier`) and multiplying them
  (`nonempty_bcArtinSchreier_tensor`, `planePairing_add`) gives `Lψ(p₁₃^*(x + x'') · x')`. The
  delta kernel then applies with `X = A × A''`, `Y = A × A' × A''`, `π = p₁₃`, fibre coordinate
  `x'` (weil-conjectures' `affineTripleProduct.isPullback_proj₁₃`), `h = x + x''`
  (`affinePlane.add`) and `i` the antidiagonal (`affineLine.isPullback_antidiagonal`).
- `arithmeticFourierKernelCohomologyReduction` is the statement
  `ArithmeticFourierKernelCohomologyReductionStatement`.
