# Reduction of the exchanged composition of local Fourier transforms

The module `Langlands.Correspondence.Laumon.LocalFourierExchangedCompositionReduction` states two
global inputs of Laumon's proof of the exchanged inversion formula and proves that, together with
the concentration of the local Fourier transforms and the Fourier inversion formula, they imply
`LocalFourierExchangedCompositionStatement` (module
`Langlands.Correspondence.Laumon.LocalFourierInverse`). The module does not prove the two global
inputs, `LocalFourierConcentrationStatement` or `ArithmeticFourierInversionStatement`.

All declarations are in the namespace `Langlands.Henniart.Laumon`.

## Source

Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil*,
Publ. Math. IHÉS 65 (1987), (2.5.6), p. 169
([numdam](https://www.numdam.org/item/PMIHES_1987__65__131_0/)). Laumon first constructs the
functorial isomorphism `a^* F^(∞',0)(F^(0,∞')(V))(1) ≅ V` for every `V` (placed at the origin of
the line in the proof). He then states that the analogous construction gives
`a^* F^(0',∞)(F^(∞,0')(V))(1) ≅ V` for `V` with all slopes `< 1` (placed at infinity), and uses
also the isomorphisms obtained by exchanging the roles of the traits `T` and `T'`. With the two
lines exchanged, the latter is the isomorphism `a'^* F^(0,∞')(F^(∞',0)(W))(1) ≅ W`, functorial in
a lisse sheaf `W` at the dual infinity `∞'` with all slopes `< 1`. This is
`LocalFourierExchangedCompositionStatement`. The analogous calculation runs as follows.

1. Let `F` be the canonical extension of `W` to the punctured line, tamely ramified at the origin
   ((2.2.2.2)), and `M` the Fourier–Deligne transform of its extension by zero `j_!F`, in
   Laumon's normalization (`j_!F` is a sheaf in degree `0`). By (2.3.1.3)(i), as in the
   computation of (2.5.5), p. 168, the restriction of `M` to the complement of the origin is a
   lisse sheaf of rank `r(W)` placed in degree `0`. At the origin, the additive rank of `M` (the
   alternating sum of the ranks of its cohomology, (2.2.1), p. 155) is `s(W)`. The stalk of `M` at
   the origin need not be concentrated in one degree: for constant `F` (trivial `W`) its geometric
   stalk is `RΓ_c(𝔾_m, ℚ̄_ℓ)[1]`, with cohomology of rank one in degrees `0` and `1`, while
   `s(W) = 0`.
2. By (2.3.2.1)(iii) and (2.4.2.1)(ii), the degree-zero vanishing cycles `R⁰Φ` of `M` at the
   origin compute `F^(∞',0)(W)`. They are the vanishing cycles of the whole complex `M`; its stalk
   at the origin enters the vanishing-cycles triangle ((2.3.2), p. 160).
3. By (2.3.3.1)(iii) and (2.4.2.1), the restriction of `M` to the punctured trait at infinity is
   the local transform at the origin of the restriction of `F` there, which is tame by (2.5.3)
   since `F` is tamely ramified at the origin, plus the local transform of `W` at infinity, which
   vanishes by the slope vanishing of (2.5.4) because the slopes of `W` are `< 1`. So `M` is
   tamely ramified at infinity.
4. Involutivity of the Fourier–Deligne transform ((1.2.2.1), Corollaire (1.2.2.3)) identifies the
   second transform of `j_!F` with the pullback of `j_!F(-1)` by the negation of the line carrying
   `F`, functorially in `F` and hence in `W`. Its restriction to the punctured trait at `∞'` is
   therefore `a'^*W(-1)`.
5. By (2.3.3.1)(iii), the restriction of the second transform to the punctured trait at `∞'` is
   the sum of local contributions of `M` at its singular points and at infinity. By
   (2.4.2.1)(iii) the term at infinity is the local transform `F^(∞,∞')` of the restriction of `M`
   to the punctured trait at infinity, a tame module by step 3, so it vanishes ((2.5.3)); and `M`
   is lisse away from the origin. Lemma (2.4.2.1)(i) identifies the contribution of the origin
   only for an input that is an extension by zero at the origin, and by step 1 the stalk of `M`
   there need not vanish. The comparison needed is its form for perverse inputs (here the perverse
   complex `M[1]`), through the vanishing cycles at the origin: the contribution of the origin is
   `F^(0,∞')` of the vanishing cycles of step 2.

Steps 4 and 5 give `a'^*W(-1) ≅ F^(0,∞')(F^(∞',0)(W))`. In the Library, both transforms are the
transform `boundedConstructibleArithmeticFourier` of the single line `fourierLine k`, and the
extension by zero is taken of `F` shifted by `1`. The first transform is then `M[1]`, a perverse
complex: its restriction to the complement of the origin is a lisse sheaf placed in degree `-1`,
its stalk at the origin may have cohomology in degrees `-1` and `0`, and the vanishing cycles
`R⁰Φ` of step 2 are its vanishing cycles in degree `-1`. The second transform is taken of the
whole complex `M[1]`. The end `∞'` is the punctured trait at infinity of that line, and the
restriction of the second transform to it is read off in degree `-1` (the cohomology sheaf
`𝓗⁻¹`).

## Statements

- `InversionTargetInfinityRestrictionStatement`: for a finite field `k` and a prime `ℓ` different
  from its characteristic, the composite functor on lisse sheaves `F` on `𝔾_m = A - {0}`
  (`gmOpen k`)

  `F ↦ j_!F[1] ↦ a^*(j_!F[1]) ⊗ ℚ̄_ℓ(-1) ↦ 𝓗⁻¹(-)|η_∞ ↦ a'^*(-)(1)`

  is naturally isomorphic to the restriction `F ↦ F|η_∞'` (`gmEndRestriction k ℓ .dualInfinity`,
  the pullback along `puncturedEndToGm k .dualInfinity`). Here `j_!F[1]` is
  `zeroExtensionFunctor k ℓ (fourierLine k) (gmOpen k)` followed by the shift by `1`; the second
  step is the target of the inversion formula exactly as in
  `ArithmeticFourierInversionStatement` (pullback along `fourierNegation k`, `a(x) = -x`, then the
  tensor product with `boundedConstructibleTateTwist ℓ (fourierLine k) (-1) 0`); the third is
  `lineEndCohomologyFunctor k ℓ .dualInfinity (-1)`, the cohomology sheaf `𝓗⁻¹` pulled back to the
  punctured trait at infinity of the line, regarded as the end `∞'`; and the last is
  `localFourierReflectionTateFunctor ℓ .dualInfinity`. The statement involves no Fourier
  transform: it is the restriction to `η_∞'` in step 4, with the reflection and Tate twist of the
  target of the inversion formula moved to the other side.
- `LocalFourierExchangedDoubleTransformStatement`: for `k`, `ℓ` as above, a nontrivial additive
  character `ψ` and every compatible system `S : LocalFourierSystem k`, there is a functor
  `Can` from the lisse sheaves at `∞'` to the lisse sheaves on `𝔾_m`, with an isomorphism
  `Can ⋙ gmEndRestriction k ℓ .dualInfinity ≅ 𝟭`, such that for every lisse lift `G` of the
  exchanged transform `F^(∞',0)` (phase `.infinityZero`) on the inputs with all slopes `< 1`
  (`endLisseSlopesLessThanOne`), the functor

  `W ↦ 𝓗⁻¹(FTψ(FTψ(j_!Can(W)[1])))|η_∞`

  (with `FTψ = boundedConstructibleArithmeticFourier k ℓ ψ` and the restriction step
  `lineEndCohomologyFunctor k ℓ .dualInfinity (-1)` as above) is a lisse lift of `F^(0,∞')`
  (phase `.zeroInfinity`) on the inputs `G(W)`, in the sense of
  `IsLocalFourierLisseLift`. In Laumon's argument `Can` is the canonical extension; the statement
  only asks for some extension functor, and it is natural in `W` because a lisse lift includes the
  compatibility with the maps induced by morphisms of inputs. It packages steps 1–3 and 5, including
  the comparison at the origin for perverse inputs.
- `LocalFourierExchangedCompositionReduction`: the implication

  `LocalFourierConcentrationStatement → ArithmeticFourierInversionStatement →
  InversionTargetInfinityRestrictionStatement → LocalFourierExchangedDoubleTransformStatement →
  LocalFourierExchangedCompositionStatement`.

## Proofs

- `nonempty_iso_of_doubleTransform`: in arbitrary categories, given functors
  `ι : A ⥤ B`, `Can : B ⥤ C`, `j : C ⥤ D`, `FT T : D ⥤ D`, `H : D ⥤ B`, `RT : B ⥤ B`,
  `res : C ⥤ B`, `G : A ⥤ Z`, `F : Z ⥤ B` and isomorphisms
  `G ⋙ F ≅ ι ⋙ Can ⋙ j ⋙ FT ⋙ FT ⋙ H`, `FT ⋙ FT ≅ T`, `j ⋙ T ⋙ H ⋙ RT ≅ res` and
  `Can ⋙ res ≅ 𝟭 B`, there is an isomorphism `G ⋙ F ⋙ RT ≅ ι`. The proof composes whiskerings of
  the four isomorphisms.
- `localFourierExchangedCompositionReduction` proves `LocalFourierExchangedCompositionReduction`.
  Given `ψ ≠ 1` and a system `S`, `LocalFourierConcentrationStatement` gives a system `S₀` for
  which every local Fourier stalk of a degree-zero lisse input is a continuous finite-model
  representation (`IsContinuousFiniteModelStalk`). The stalk actions of `S₀` and `S` agree
  (`localFourierStalkAction_eq_of_systems`, module
  `Langlands.Correspondence.Laumon.LocalFourierStalkCanonicity`), so the same holds for `S`, and
  `exists_isLocalFourierLisseLift` (module `Langlands.Correspondence.Laumon.LocalFourierLisseLift`)
  gives a lisse lift `F` of `F^(0,∞')` on all inputs at the origin and a lisse lift `G` of
  `F^(∞',0)` on the inputs with slopes `< 1`. Restricting the lift data of `F` along `G`
  (`IsLocalFourierLisseLift.precomp`, module `Langlands.Correspondence.Laumon.FourierEndFunctors`)
  shows that `G ⋙ F` lifts `F^(0,∞')` on the inputs `G(W)`. The functor of
  `LocalFourierExchangedDoubleTransformStatement` lifts the same phase on the same inputs, so
  `nonempty_iso_of_isLocalFourierLisseLift` gives `G ⋙ F ≅ ι ⋙ Can ⋙ j ⋙ FTψ ⋙ FTψ ⋙ H`. The
  first clause of `ArithmeticFourierInversionStatement` gives `FTψ ⋙ FTψ ≅ T`, and
  `InversionTargetInfinityRestrictionStatement` gives `j ⋙ T ⋙ H ⋙ RT ≅ res`;
  `nonempty_iso_of_doubleTransform` then yields
  `G ⋙ F ⋙ localFourierReflectionTateFunctor ℓ .dualInfinity ≅ ι`, which together with the two
  lifts is the conclusion of `LocalFourierExchangedCompositionStatement`.
