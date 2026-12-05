# Inputs of the vanishing cycles at the origin of the first transform

Module `Langlands.Correspondence.Laumon.FourierOriginCyclesInputs`, namespace
`Langlands.Henniart.Laumon`.

`FourierZeroExtendedShiftOriginCyclesStatement` (module
`LocalFourierExchangedDoubleTransformReduction`) asks, for a nontrivial additive character `ψ`
and every local system `T : LocalFourierSystem k`, for a functor `Y` from lisse sheaves `F` on
`𝔾_m = A - {0}` to lisse sheaves on the punctured trait `η₀` at the origin of the dual line, and
a natural map `q : 𝓕ψ(j_!F[1])|_{T₀}[-1] ⟶ j₀! Y(F)` with cone pulled back from `Spec k`, such
that `Y` lifts `F^(∞',0)` (the phase `.infinityZero`) on the inputs `F|η_∞'`. This module states
one new input and the implication from it and `LocalFourierInfinityZeroNaturalStalkStatement`
(module `LocalFourierFiniteTargetPhaseInputs`) to that target. It proves neither.

## Laumon's argument

Let `k` be a finite field, `ℓ ≠ char k` a prime, `ψ ≠ 1` an additive character of `k`, and `K` a
perverse complex on the affine line `A`, with transform `K' = 𝓕ψ(K)` on the dual line `A'` (both
are the Library line `fourierLine k`). Let `T₀` be the henselian trait of `A'` at the origin `0'`,
with closed point `s`, generic point `η₀`, inclusion `j₀ : η₀ ⟶ T₀` and structure map
`b : T₀ ⟶ Spec k`.

1. Laumon (1987), (2.3.2), printed pp. 159–160. `K'` is perverse, so `R Φ_{η̄}(K')` at `0'` is
   concentrated in degree `-1`. Write `M = K'|_{T₀}[-1]` and `P = Rb_* M`. Because `T₀` is
   henselian, `P` is the restriction of `M` to the closed point. The map `Lb^* P ⟶ M` adjoint to
   the identity of `P` is invertible at `s̄`, and at `η̄` it is the specialization map
   `M_s̄ ⟶ M_η̄`. So its cone is the extension by zero `j₀! V` of the lisse sheaf
   `V = R⁻¹Φ_{η̄}(K')` on `η₀` (SGA 7 XIII (1.4.2.2)). This gives a distinguished triangle
   `Lb^* P ⟶ M ⟶ j₀! V ⟶ Lb^* P[1]`, natural in `K`.
2. Proposition (2.3.2.1) (iii), printed p. 160. `R Φ_{η̄}(K')` is the stalk at `(∞, s̄)` of the
   vanishing cycles of the shifted extended kernel `B_K[1]` on the finite chart
   `(D × A') ×_{A'} S_{0'} ⟶ S_{0'}`, `D = ℙ¹ ⊇ A`, compatibly with the Galois actions and
   functorially in `K`.
3. Lemme (2.4.2.1) (ii), printed p. 162. If `K|η_∞ ≅ W[1]` for a lisse sheaf `W` on the punctured
   trait at `∞`, degree `-1` of that stalk is the local Fourier transform `F^(∞,0')(W)`.

For `K = j_!F[1]`, with `F` lisse on `𝔾_m`, the representative `K|η_∞ ≅ (F|η_∞)[1]` holds by
restriction, and steps 1–3 compute `R⁻¹Φ_{η̄}(𝓕ψ(j_!F[1]))` as `F^(∞,0')(F|η_∞)`. Laumon uses
this in (2.5.6), printed p. 169. `FourierOriginVanishingCyclesStatement` below is steps 1 and 2 in
the natural form that a lift of a functor needs. `LocalFourierInfinityZeroNaturalStalkStatement`
is step 3 in natural form.

## Notation

These abbreviations are defined in the module. `k` is a field, `ℓ` a prime with
`ringChar k ≠ ℓ`, `ψ : AddChar k (PadicAlgCl ℓ)` and `Λ = Profinite.padicAlgClRingObj ℓ`.

- `finiteFourierOriginChart k`: the finite chart `(D × A') ×_{A'} S_{0'} ⟶ S_{0'}` over the
  henselian trait at the origin of the dual line. It is
  `fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k k 0)`, the chart
  of `FourierFiniteVanishingCyclesStatement` at `κ = k`, `a = 0`.
- `finiteFourierOriginStalk ℓ ψ K`: `R⁻¹Φ(B_K[1])_{(∞, s̄)}`. This is degree `-1` of the stalk
  (`pointStalkCohomology`) at the geometric point `finiteFourierInfinityStrictPoint k 0` of the
  vanishing cycles `finiteFourierChartVanishingCycles ℓ ψ 0 K` on that chart.
- `finiteFourierOriginStalkAction ℓ ψ S K σ`: the action of `σ` in the arithmetic Galois group
  `Gal(endGenericClosure k / endField k)` on `R⁻¹Φ(B_K[1])_{(∞, s̄)}`. It is degree `-1` of
  `rationalPointStalkAction`, formed with the action maps `S.act` of a system
  `S : VanishingCyclesMaps (endStrictRingHom k) (finiteFourierOriginChart k)` at the rational
  point `finiteFourierInfinityPoint k 0`. It is the action in
  `LocalFourierInfinityZeroNaturalStalkStatement`.
- `finiteFourierOriginStalkMap ℓ ψ S g`: for `g : K ⟶ K'`, the map
  `R⁻¹Φ(B_K[1])_{(∞, s̄)} ⟶ R⁻¹Φ(B_{K'}[1])_{(∞, s̄)}`. It is degree `-1` of
  `finiteFourierOriginChartStalkMap ℓ ψ S g` (module `LocalFourierFiniteTargetPhaseInputs`), the
  map induced by the map of chart kernels and `S.map`. It is the map in the naturality clause of
  `LocalFourierInfinityZeroNaturalStalkStatement`.

## `FourierOriginVanishingCyclesStatement`

For every finite field `k` (universe `u`), prime `ℓ ≠ char k` and additive character `ψ ≠ 1`
there is a system `S` of vanishing-cycles maps on `finiteFourierOriginChart k` with `S.IsSystem`
such that the following holds for every category `C` (universes `v`, `w`) and functor
`K : C ⥤ Dᵇc(A)` all of whose values have perverse Weil realization (`IsCurvePerverse` of
`weilRealization`). There are

- a functor `V : C ⥤ LocalFourierEndLisse k ℓ .zero` to lisse sheaves on `η₀`;
- a natural transformation
  `q : K ⋙ boundedConstructibleArithmeticFourier k ℓ ψ ⋙ originTraitShiftedRestriction k ℓ ⟶
  V ⋙ originZeroExtensionInput k ℓ`, that is, maps `𝓕ψ(K X)|_{T₀}[-1] ⟶ j₀! V X`, natural in `X`;
- for every `X`, a `ℚ̄_ℓ`-linear isomorphism `θ X` from the monodromy representation
  `fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (V X)` to
  `R⁻¹Φ(B_{K X}[1])_{(∞, s̄)}`, read as a `ℚ̄_ℓ`-module through `localFourierStalkScalars ℓ`;

such that

- for every `X` there are a complex `P` on `Spec k` and a distinguished triangle
  `Lb^* P ⟶ 𝓕ψ(K X)|_{T₀}[-1] ⟶ j₀! V X ⟶ Lb^* P[1]` with second arrow `q X`, where
  `b = endTraitBase k`;
- each `θ X` is an identification (`IsLocalFourierStalkIdentification`) of the monodromy
  representation with the action `finiteFourierOriginStalkAction ℓ ψ S (K X)`;
- `θ` is natural: for `g : X ⟶ Y` and `x` in the stalk of `V X`, `θ Y` of the stalk map of `V g`
  at `x` (`lisseStalkMap`) is the image of `θ X x` under
  `finiteFourierOriginStalkMap ℓ ψ S (K g)`.

The triangle and `q` are step 1 of Laumon's argument, with `V X = R⁻¹Φ_{η̄}(𝓕ψ(K X))`. The
identifications `θ` are step 2, Proposition (2.3.2.1) (iii) at `a' = 0'`, made natural in `X`.
The statement asserts that some system `S` works. On the target side it uses the canonical
monodromy of `V X` and needs no system. The triangle has the same form as the one in
`FourierZeroExtendedShiftOriginCyclesStatement`.

## `FourierZeroExtendedShiftOriginCyclesReduction`

`FourierOriginVanishingCyclesStatement.{u, u + 2, u + 1} →
LocalFourierInfinityZeroNaturalStalkStatement.{u} →
FourierZeroExtendedShiftOriginCyclesStatement.{u}`.

The universes `u + 2` and `u + 1` are those of the category `LisseSheaf ℓ (gmOpen k)` of lisse
sheaves on `𝔾_m`, the source of the functor `F ↦ j_!F[1]` to which the first input is applied.
The system `S` of the first input is passed to
the second input, which holds for every `S` and every local system `T`. The representative
`(j_!F[1])|η_∞ ≅ (F|η_∞)[1]` follows from restriction and needs no input.

## References

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), 131–210: (2.3.2) and Proposition (2.3.2.1), printed
  pp. 159–160; Lemme (2.4.2.1), printed p. 162; (2.5.6), printed p. 169.
- P. Deligne, *Le formalisme des cycles évanescents*, SGA 7 II, Exposé XIII, LNM 340 (1973),
  (1.4.2.2): the specialization triangle on a henselian trait.
