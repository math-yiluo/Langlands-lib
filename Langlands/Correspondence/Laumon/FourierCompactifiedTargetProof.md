# The arithmetic Fourier transform over the compactified target: proof

Module `Langlands.Correspondence.Laumon.FourierCompactifiedTargetProof`. The theorem
`Langlands.Henniart.Laumon.arithmeticFourierCompactifiedTarget` proves
`Langlands.Henniart.Laumon.ArithmeticFourierCompactifiedTargetStatement` (module
`Langlands.Correspondence.Laumon.FourierRealization`) at its universe parameter `u`.

## The statement

Let `k` be a finite field, `ℓ ≠ char k` a prime and `ψ : k → ℚ̄_ℓ` an additive character. Write
`A' = fourierLine k`, `D' = fourierDualCompletion k` (the projective line over `k`),
`j = fourierDualChart k : A' ↪ D'`, and `q̄ : D × D' → D'` for the projection
`Scheme.overProjectiveLineProj (fourierDualCompletion k)`. For a bounded constructible
`ℚ̄_ℓ`-complex `K` on `A`, let `B̄_K = extendedFourierKernel k ℓ ψ K` be the complex on `D × D'`.
The statement asserts natural isomorphisms in `K`:

1. `j^* Rq̄_* B̄_K[1] ≅ FTψ(K)`;
2. `Rq̄_* B̄_K[1] ≅ j_! FTψ(K)`,

where `FTψ = boundedConstructibleArithmeticFourier k ℓ ψ`, `Rq̄_*` is
`boundedConstructibleLowerStarOfIsProper`, `j^*` is `boundedConstructibleUpperStar` and `j_!` is
`boundedConstructibleOpenImmersionLowerShriek`.

**Origin.** Part (2) corresponds to Laumon 1987, equation (1.4.1.1), p. 148: in Laumon's notation,
`α'_! 𝓕ψ(K) = Rpr̄'_*(pr̄^* α_! K ⊗ L̄ψ(xx'))[1]` functorially in `K`, where
`α : A ↪ D`, `α' : A' ↪ D'` (here `j`), `pr̄'` (here `q̄`) and `pr̄` are the projections of
`D × D'`, and `L̄ψ(xx') = (α × α')_! Lψ(xx')`. The projection formula for `α × α'` and
`α^* α_! K ≅ K` identify Laumon's complex `pr̄^* α_! K ⊗ L̄ψ(xx')` with
`(α × α')_!(pr^* K ⊗ Lψ(xx'))`. That complex is two successive extensions by zero of
`pr^* K ⊗ Lψ(xx')`, along `A × A' ↪ D × A'` and then along `D × A' ↪ D × D'`, which is how
`B̄_K` is defined. Part (1) is the restriction of this formula to the open target `A'`.

The statement page cites Laumon (2.3.2.1)(iii), p. 160, and (2.3.3.1)(iii), p. 161. Those
propositions are local applications of the same compactified kernel for perverse `K`. The first
identifies the degree `−1` vanishing cycles of `𝓕ψ(K)` at a closed point of `A'` with vanishing
cycles of the kernel at a point of `D × A'` over it. The second decomposes the local monodromy of
`𝓕ψ(K)` at `∞'` into vanishing-cycle modules of the kernel at points of `D × {∞'}`. Neither
local statement is part of the Lean statement or of this proof.

## The proof

The proof proves (2) first and deduces (1) from it.

**The cartesian square** (`isPullback_fourierCompletionChart`). Let
`p : D × A' → A'` be the proper part `(fourierProjectionCompactification k).overG` and
`i' = fourierCompletionChart k : D × A' ↪ D × D'`. The square

```
D × A' --i'--> D × D'
  |p             |q̄
  v              v
  A'  ---j--->   D'
```

is cartesian in `Over (Spec k)`. weil-conjectures' `Scheme.isPullback_overProjectiveLineMap`
says that the projective line over `A'` is the base change along `j` of the projective line over
`D'`. That gives the square in schemes (after `IsPullback.flip`). The square commutes in
`Over (Spec k)` because its image in schemes commutes (`Over.OverMorphism.ext`). Then
`IsPullback.of_map` along the forgetful functor `Over.forget`, which reflects pullbacks, gives the
cartesian square in `Over (Spec k)`.

**Part (2)** (`extendedFourierKernelLowerStarIso`). For a cartesian square with `j`, `i'` open
immersions and `q̄` proper, weil-conjectures has the exchange morphism
`boundedConstructibleLowerStarOpenImmersionLowerShriekExchange : Rp_* ⋙ j_! ⟶ i'_! ⋙ Rq̄_*`
on bounded constructible `ℚ̄_ℓ`-complexes. By
`isIso_boundedConstructibleLowerStarOpenImmersionLowerShriekExchange_padicAlgCl` it is an
isomorphism; this is proper base change in the form of compatibility of proper pushforward with
extension by zero. By definition, `B̄_K` is `i'_! B_K` with `B_K = fourierKernelZeroExtension k ℓ
ψ K`. Also by definition, `FTψ(K)` is `Rp_* B_K[1]`, since
`boundedConstructibleLowerShriekOfCompactification` is `c.overI_! ⋙ Rp_*` and `Rp_*` is
`boundedConstructibleLowerStarOfIsProper`. Applying the inverse of the exchange isomorphism to
`B_K` and shifting gives `Rq̄_* B̄_K[1] ≅ (j_! Rp_* B_K)[1]`. The commutation of `j_!` with the
shift (`Functor.commShiftIso`) turns the right side into `j_! (Rp_* B_K[1]) = j_! FTψ(K)`.

**Part (1)** (`extendedFourierKernelRestrictionIso`). Apply `j^*` to the isomorphism of part (2).
`j^* j_! FTψ(K) ≅ FTψ(K)` by the unit of the adjunction
`boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction : j_! ⊣ j^*`. The unit is an
isomorphism because `j_!` is fully faithful
(`isIso_boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction_unit`).

The statement Markdown in `FourierRealization.md` describes (1) as base change along `A' ↪ D'`,
and (2) as (1) together with the vanishing of the stalk at `∞'`. The Lean proof does not compute
the stalk at `∞'`: the exchange isomorphism of the cartesian square gives (2) directly, for all
`K` at once, and (1) follows from (2).

## Axioms

`#print axioms Langlands.Henniart.Laumon.arithmeticFourierCompactifiedTarget` lists only
`propext`, `Classical.choice` and `Quot.sound`.

## Imports

The module imports only `Langlands.Correspondence.Laumon.FourierRealization` (the statement). The
weil-conjectures results it uses come through that import:

- `Scheme.isPullback_overProjectiveLineMap`
  (`WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LineOver`);
- `boundedConstructibleLowerStarOpenImmersionLowerShriekExchange` and
  `isIso_boundedConstructibleLowerStarOpenImmersionLowerShriekExchange_padicAlgCl`
  (`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ShriekCompositionPadicAlgCl`);
- `boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction`
  (`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructible`) and the
  instance `isIso_boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction_unit`
  (`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenClosedComplement`);
- the `CommShift` instance of `boundedConstructibleOpenImmersionLowerShriek`
  (`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleShift`).

It imports no Mathlib module directly.
