# Reduction of the left composition isomorphism to global comparisons

Module `Langlands.Correspondence.Laumon.LocalFourierLeftCompositionReduction`, namespace
`Langlands.Henniart.Laumon`.

`LocalFourierLeftCompositionStatement` (module `LocalFourierInverse`) is Laumon's isomorphism
`a^* F^(∞',0)(F^(0,∞')(V))(1) ≅ V` of (2.5.6), printed p. 169: for a nontrivial additive
character `ψ` and every compatible system `S`, there are lisse lifts `F` of `F^(0,∞')` and `G` of
the exchanged transform `F^(∞',0)` on all lisse inputs, with `F ⋙ G ⋙
localFourierReflectionTateFunctor ℓ .zero ≅ 𝟭 _`. This module states the three global inputs of
Laumon's proof as Lean propositions and proves that, together with
`LocalFourierConcentrationStatement` (module `LocalFourierComparison`), they imply the target
(`LocalFourierLeftCompositionReductionStatement`, proved by
`localFourierLeftCompositionReduction`). The module does not prove the three inputs or the
concentration statement.

## Laumon's argument

Let `V` be a lisse sheaf on the punctured trait `η₀` at `0`, and let `F` be its canonical
extension to `𝔾_m = A - {0}` (Théorème (2.2.2.2), printed p. 157). `F` is tame at `∞`. Write
`j : 𝔾_m → A` for the inclusion and `𝓕 = 𝓕ψ` for the Fourier transform. Laumon composes three
isomorphisms, functorial in `F` and hence in `V`:

1. by (2.3.3.1), (2.4.2.1) (i) and (iii) and (2.5.3), the restriction of `𝓕(j_!F)` to the
   punctured trait `η'_∞'` at the infinity of the dual line is `F^(0,∞')(V)`;
2. by (2.3.2.1) and (2.4.2.1) (ii), the vanishing cycles at `0` of `𝓕(𝓕(j_!F))` are
   `F^(∞',0)` of that restriction;
3. by involutivity (Théorème (1.2.2.1), printed p. 141; Corollaire (1.2.2.3), printed p. 143),
   `𝓕(𝓕(j_!F)) ≅ a^*j_!F(-1)` with `a = -1`.

## The functors

The global transform is `boundedConstructibleArithmeticFourier k ℓ ψ`, Laumon's
`FTψ(K) = Rpr'_!(pr^*K ⊗ Lψ(xx'))[1]`. Write `M = FTψ(j_!F)` for the bounded constructible
complex on the dual line `A'`, where `F` is lisse on `𝔾_m` and `j_!F` is placed in degree `0`.
`M` need not be concentrated in degree `0`. For the constant sheaf `F`, the stalk of `M` at `0'`
is `RΓ_c(𝔾_m ⊗ k̄, F)[1]`, which has nonzero cohomology in degree `1`. If `F` is tame at `∞`, the
restriction of `M` to the punctured trait at `∞'` is a lisse sheaf in degree `0` (Laumon (2.5.5),
printed p. 168, gives this description on `A' - {0'}`), represented by `𝓗⁰(M)|η'_∞'`. The double
transform applies `FTψ` to the full complex `M`. From the functors of the module
`FourierEndFunctors`, this module defines:

- `gmTameAtInfinity k ℓ`: the property of a lisse sheaf on `𝔾_m` of being tame at `∞`
  (`IsTameLisseAt k ℓ .infinity`);
- `gmZeroExtensionFunctor k ℓ`: `F ↦ j_!F` from lisse sheaves on `gmOpen k` to bounded
  constructible complexes on the line `fourierLine k`;
- `gmFourierDualInfinityFunctor k ℓ ψ`: `F ↦ 𝓗⁰(FTψ(j_!F))|η'_∞'`, the restriction to the
  punctured end trait `.dualInfinity` through `puncturedEndToLine` (coordinate `1/x'`);
- `gmFourierSquareZeroFunctor k ℓ ψ`: `F ↦ 𝓗⁰(FTψ(FTψ(j_!F)))|η₀`. The composite of the two
  transforms is formed on complexes before the cohomology sheaf in degree `0` is taken.

The restriction `F ↦ F|η₀` is `gmEndRestriction k ℓ .zero`.

## The input statements

All three quantify over finite fields `k`, primes `ℓ ≠ char k` and nontrivial `ψ`.

- `LocalFourierZeroInfinityGlobalStatement` (second display of (2.5.6)): for every compatible
  system `S`, `gmFourierDualInfinityFunctor k ℓ ψ` lifts the phase `.zeroInfinity`
  (`F^(0,∞')`) on the inputs `F|η₀`, for `F` running over the lisse sheaves on `𝔾_m` tame at
  `∞`. In Lean, the input and output functors are restricted to the full subcategory
  `(gmTameAtInfinity k ℓ).FullSubcategory`, and the lift is `IsLocalFourierLisseLift`.
- `LocalFourierInfinityZeroGlobalStatement` (first display of (2.5.6)): for every `S`,
  `gmFourierSquareZeroFunctor k ℓ ψ` lifts the phase `.infinityZero` (`F^(∞',0)`) on the inputs
  `gmFourierDualInfinityFunctor k ℓ ψ`, again over `F` tame at `∞`. Laumon states this for the
  vanishing cycles at `0`. The stalk at `0` of `𝓕(𝓕(j_!F)) ≅ a^*j_!F(-1)` is zero, so the
  vanishing cycles at `0` are the restriction to `η₀`.
- `FourierInvolutivityZeroEndStatement` (involutivity at `0`): a natural isomorphism
  `gmFourierSquareZeroFunctor k ℓ ψ ⋙ localFourierReflectionTateFunctor ℓ .zero ≅
  gmEndRestriction k ℓ .zero`, that is `a^*(𝓗⁰(FTψ(FTψ(j_!F)))|η₀)(1) ≅ F|η₀`, naturally in
  every lisse sheaf `F` on `𝔾_m`. Here `a` is the reflection `puncturedEndReflection` (`t ↦ -t`)
  of the punctured trait, which corresponds to `x ↦ -x` on `A`. This is (1.2.2.1) for `r = 1`,
  restricted to `η₀`, where `j_!F` restricts to `F|η₀`.

Laumon applies these comparisons to the canonical extension of `V`. The first two inputs are
stated for every lisse sheaf `F` on `𝔾_m` tame at `∞`, and the involutivity input for every
lisse sheaf on `𝔾_m`; this is the generality of the results cited. For instance, by (2.3.3.1)
(iii), the generic stalk at `∞'` of the transform of the perverse sheaf `j_!F[1]`, whose only
singular point at finite distance is `0`, is the sum of a local term at `(0,∞')` and a local
term at `(∞,∞')`. By (2.4.2.1) (i) and (iii) these are `F^(0,∞')(F|η₀)` and
`F^(∞,∞')(F|η_∞)`, and the second vanishes because `F` is tame at `∞` (Proposition (2.5.3.1),
printed p. 165).

`LocalFourierLeftCompositionReductionStatement` is the implication

`LocalFourierConcentrationStatement → LocalFourierZeroInfinityGlobalStatement →
LocalFourierInfinityZeroGlobalStatement → FourierInvolutivityZeroEndStatement →
LocalFourierLeftCompositionStatement`,

all at the universe `u` of the fields.

## Proof

`isContinuousFiniteModelStalk_of_concentration` is a lemma of this module.
`LocalFourierConcentrationStatement` provides some compatible system `S₀` for which every local
Fourier stalk of every lisse input is a continuous finite-model representation. The arithmetic
action on a local Fourier stalk does not depend on the system
(`localFourierStalkAction_eq_of_systems`, module `LocalFourierStalkCanonicity`). So the same
holds for an arbitrary system `S`, for every phase and every lisse input on the punctured trait
(all punctured end traits are the spectrum of `endField k`).

`localFourierLeftCompositionReduction`. Fix `k`, `ℓ`, `ψ ≠ 1` and a system `S`.

1. `exists_canonicalExtensionFunctor k ℓ .zero` (module `CanonicalExtensionFunctor`) gives a
   functor `Φ` from lisse sheaves on `η₀` to lisse sheaves on `𝔾_m`. It comes with an
   isomorphism `e : Φ ⋙ gmEndRestriction k ℓ .zero ≅ 𝟭 _`, and its values are tame at `∞`.
   So `Φ` lifts to `Φ'` into `(gmTameAtInfinity k ℓ).FullSubcategory` (`ObjectProperty.lift`).
2. By the previous lemma, `exists_isLocalFourierLisseLift` (module `LocalFourierLisseLift`)
   gives lifts `F` of `.zeroInfinity` and `G` of `.infinityZero` on the identity inputs. These
   are the two lifts of the target.
3. Write `U₀ = gmEndRestriction k ℓ .zero`, `T = gmFourierDualInfinityFunctor k ℓ ψ` and
   `Y = gmFourierSquareZeroFunctor k ℓ ψ`. Precomposition (`IsLocalFourierLisseLift.precomp`,
   module `FourierEndFunctors`) with `Φ'` turns the first two inputs into lifts `Φ ⋙ T` of
   `.zeroInfinity` on the inputs `Φ ⋙ U₀`, and `Φ ⋙ Y` of `.infinityZero` on the inputs
   `Φ ⋙ T`. Precomposition with `Φ ⋙ U₀` and `Φ ⋙ T` gives lifts `(Φ ⋙ U₀) ⋙ F` and
   `(Φ ⋙ T) ⋙ G` on the same inputs.
4. Lifts of the same phase on the same inputs are naturally isomorphic
   (`nonempty_iso_of_isLocalFourierLisseLift`, module `LocalFourierLisseLift`). This gives
   `i₁ : (Φ ⋙ U₀) ⋙ F ≅ Φ ⋙ T` and `i₂ : (Φ ⋙ T) ⋙ G ≅ Φ ⋙ Y`. The involutivity input gives
   `j : Y ⋙ R ≅ U₀`, where `R = localFourierReflectionTateFunctor ℓ .zero`.
5. The required isomorphism is the composite
   `F ⋙ G ⋙ R ≅ (Φ ⋙ U₀) ⋙ F ⋙ G ⋙ R ≅ (Φ ⋙ T) ⋙ G ⋙ R ≅ (Φ ⋙ Y) ⋙ R ≅ Φ ⋙ U₀ ≅ 𝟭 _`.
   It is built, up to unitors and associators, from `e⁻¹`, `i₁`, `i₂`, `j` and `e`.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987): (2.5.6), printed p. 169; Théorème (1.2.2.1), printed
  p. 141; Corollaire (1.2.2.3), printed p. 143; Théorème (2.2.2.2), printed p. 157; (2.5.5),
  printed p. 168; (2.3.2.1), (2.3.3.1), (2.4.2.1) and (2.5.3), cited in (2.5.6).
