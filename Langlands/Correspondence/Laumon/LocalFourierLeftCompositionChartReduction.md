# Reduction of the left composition isomorphism to the chart comparisons

Module `Langlands.Correspondence.Laumon.LocalFourierLeftCompositionChartReduction`, namespace
`Langlands.Henniart.Laumon`.

This module states and proves `LocalFourierLeftCompositionChartReductionStatement`. It also
proves `fourierInvolutivityZeroEnd_of_inversion`. It proves the implications, not their
premises.

## Source

Laumon (1987), (2.5.6), printed p. 169, proves that the exchanged local Fourier transform
inverts `F^(0,∞')` on the left: `a^* F^(∞',0)(F^(0,∞')(V))(1) ≅ V`. The proof is a global
calculation on the line for the extension by zero of the canonical extension of `V`. It uses the
comparisons of the global transform with the local ones at the origin and at infinity ((2.3.2.1),
(2.3.3.1), (2.4.2.1), (2.5.3)) and the inversion formula (Théorème (1.2.2.1), printed p. 141,
and Corollaire (1.2.2.3), printed p. 143). In the Library, `LocalFourierLeftCompositionStatement`
(module `LocalFourierInverse`) is the natural, lift-valued form of this isomorphism.

## The statement

`LocalFourierLeftCompositionChartReductionStatement` is the implication

`LocalFourierConcentrationStatement.{u} → LocalFourierOriginPhaseLiftStatement.{u, u + 2, u + 1} → LocalFourierFiniteTargetPhaseLiftStatement.{u, u + 2, u + 1} → ArithmeticFourierInversionStatement.{u} → LocalFourierLeftCompositionStatement.{u}`.

Its premises are:

- `LocalFourierConcentrationStatement` (module `LocalFourierComparison`, Laumon Proposition
  (2.4.2.2), printed p. 163): for some compatible system, the vanishing cycles of the unshifted
  local Fourier kernels are supported at the closed pair, concentrated in degree one, with
  continuous finite-model monodromy;
- `LocalFourierOriginPhaseLiftStatement` (module `LocalFourierOriginPhaseLift`): the phase of the
  origin in the transform at `∞'`, as a lisse lift of `F^(0,∞')` (Laumon (2.3.3.1) (iii),
  (2.4.2.1) (i), (iii), (2.5.3));
- `LocalFourierFiniteTargetPhaseLiftStatement` (module `LocalFourierFiniteTargetPhaseLift`): the
  phase of infinity in the vanishing cycles of the transform at the origin, as a lisse lift of
  `F^(∞,0')` (Laumon (2.3.2), (2.3.2.1) (iii), (2.4.2.1) (ii));
- `ArithmeticFourierInversionStatement` (module `FourierRealization`): the inversion formula.

Both phase statements quantify over a source category in universes `v`, `w`. Here they are taken
at `v = u + 2`, `w = u + 1`, the universes of the category `(gmTameAtInfinity k ℓ).FullSubcategory`
of lisse sheaves on `𝔾_m` tame at `∞` to which the proof applies them.

## Involutivity at the origin

`fourierInvolutivityZeroEnd_of_inversion` proves
`ArithmeticFourierInversionStatement → FourierInvolutivityZeroEndStatement`. It takes an
inversion isomorphism `α : 𝓕ψ ⋙ 𝓕ψ ≅ a^*(-) ⊗ Q̄ℓ(-1)` from the first part of the inversion
statement. Whiskered by `j_!` on the left and by `𝓗⁰(-)|η₀` followed by
`localFourierReflectionTateFunctor ℓ .zero` on the right, `α` identifies
`a^*(𝓗⁰(𝓕ψ(𝓕ψ(j_!F)))|η₀)(1)` with `a^*(𝓗⁰(a^*(j_!F) ⊗ Q̄ℓ(-1))|η₀)(1)`. The restriction of the
inversion target, `inversionTargetEndRestrictionIso k ℓ .zero 0` (module
`InversionTargetEndRestriction`), identifies the latter with `F|η₀`. The shift by `0` in that
isomorphism is removed with `shiftFunctorZero`.

## The proof

`localFourierLeftCompositionChartReduction` applies the published reduction
`localFourierLeftCompositionReduction` (module `LocalFourierLeftCompositionReduction`). The three
global premises of that reduction are supplied as follows:

- `LocalFourierZeroInfinityGlobalStatement` by `localFourierZeroInfinityGlobalReduction`
  (module `LocalFourierZeroInfinityGlobalReduction`) from the finite-origin phase statement;
- `LocalFourierInfinityZeroGlobalStatement` by `localFourierInfinityZeroGlobalReduction`
  (module `LocalFourierInfinityZeroGlobalReduction`) from the finite-target phase statement and
  the inversion formula;
- `FourierInvolutivityZeroEndStatement` by `fourierInvolutivityZeroEnd_of_inversion` from the
  inversion formula.
