# Twists of vanishing cycles by lines from the base: the reduction to three inputs

The module `Langlands.Correspondence.Laumon.VanishingBaseLineReductionStatement` states three
propositions from which the two statements `VanishingBaseLineTensorStatement` and
`LocalFourierBaseLineTensorStatement` of `Langlands.Correspondence.Laumon.LocalFourierBaseChange`
follow, and states the two implications. It defines one auxiliary map,
`specialBaseLineActionScalar`. It states the five propositions and does not prove them.

Sources: Laumon (1987), (2.5.2), printed p. 165; SGA 7 XIII (2.1.1)–(2.1.2), printed pp. 98–100;
Henniart (1988), §4.3; the paragraph S4 of §2 and the line comparison under the §4.5 table of the
design note `notes/henniart/laumon-local-fourier-weil-conjectures-design.md`.

## Notation

As in `LocalFourierBaseChange`: `k` is a field, `f : X ⟶ Spec (endRing k)` a chart over the end
trait, `X^nr = strictChart (endStrictRingHom k) f` its strict chart with special fibre `Y =
strictChartSpecial (endStrictRingHom k) f` and inclusion `i = (traitNearbyModel _ f).i`. For a
complex `W₀` on `Spec k`, `W₀|_X = chartBaseLine f Λ W₀` and `W = strictBaseLine f Λ W₀` are its
pullbacks to `X` and to `X^nr`. `Φ(B) = vanishingCycles Λ f B`. For `σ` in the Galois group of
the separable generic closure, `s_σ = strictChartSpecialGalois f σ hσ` with
`hσ = strictRingGalois_comp_endStrictRingHom σ`. `L(s_σ)^*` and `Li^*` are monoidal, with unit
isomorphisms `εIso`. For a prime `ℓ`, `Λ = Profinite.padicAlgClRingObj ℓ` (coefficients `ℚ̄_ℓ`)
and `L = unramifiedLineComplex ℓ χ` is the complex of the arithmetic unramified line of a
character `χ` (`unramifiedLine`, `Langlands.Correspondence.Laumon.UnramifiedLines`).

## Definition

`specialBaseLineActionScalar f Λ W₀ t σ hσ : 𝟙 ⟶ 𝟙`, for a trivialization `t : W ≅ 𝟙` on the
strict chart, is the endomorphism of the unit of the derived category of `Y`
```
𝟙 ≅ L(s_σ)^* 𝟙 ≅ L(s_σ)^* Li^* 𝟙 ⟶ L(s_σ)^* Li^* W ⟶ Li^* W ⟶ Li^* 𝟙 ≅ 𝟙
```
formed by the unit isomorphism of `L(s_σ)^*`, `L(s_σ)^*` of the unit isomorphism of `Li^*` followed
by `Li^* t⁻¹`, the arithmetic action `specialFibreAction Λ f (W₀|_X) σ hσ` on `Li^* W`, and `Li^* t`
followed by the inverse unit isomorphism of `Li^*`: the action of `σ` on the special restriction of
`W`, carried to the unit object by `t`.

## Statements

- `VanishingBaseLineSystemStatement`: for every finite field `k` and every chart
  `f : X ⟶ Spec (endRing k)` there are maps `S : VanishingCyclesMaps (endStrictRingHom k) f` on the
  vanishing cycles with `S.IsFunctorial`, `S.IsEquivariant` and `S.IsCoefficientCompatible`, and a
  family `θ : VanishingBaseLineTwistFamily f` with `IsVanishingBaseLineSystem f S θ`. This is the
  part of `VanishingBaseLineTensorStatement` before the unramified lines, without the generic-fibre
  comparisons of `VanishingCyclesMaps.IsSystem` (SGA 7 XIII (2.1.1)–(2.1.2), Laumon (2.5.2)).
- `UnramifiedStrictLineStatement`: for every finite field `k`, prime `ℓ` and unramified character
  `χ` in `LocalNumerical.ladicUnramifiedCharacters (LaurentSeries k) (SeparableClosure
  (LaurentSeries k)) ℓ`:
  1. `L` is dualizable;
  2. for every chart `f`, the pullback `W` of `L` to the strict chart is isomorphic to the unit;
  3. for every chart `f`, rational point `x₀ : Spec k ⟶ X` over the closed point of the trait,
     trivialization `t : W ≅ 𝟙`, element `σ'` of the absolute Galois group of `k((t))` with
     restriction `σ = completionRestriction k σ'`, complex `C` on `Y`, degree `n` and element `v`
     of the `n`-th cohomology of the stalk complex of `C` at the lift `rationalStrictChartPoint x₀
     hx₀`, the map induced on that cohomology by `C ≅ C ⊗ 𝟙 ⟶ C ⊗ 𝟙 ≅ C`, with
     `specialBaseLineActionScalar f Λ L t σ hσ` in the middle, sends `v` to `χ(σ') • v`
     (`Profinite.PadicAlgCl.constRingHom ℓ (χ σ')`).

  This is the geometry of S4 of the design note: the line becomes constant on the strict chart,
  and the arithmetic action on its fibre at the geometric point is the residue character of `χ`.
- `LocalFourierKernelBaseLineStatement`: for every finite field `k`, prime `ℓ ≠ char k`, character
  `ψ`, phase `φ` and complex `W₀` on `Spec k` with coefficients `ℚ̄_ℓ`, there is a natural
  isomorphism of functors on the derived category of the punctured trait `η`
  ```
  tensorRight (W₀|_η) ⋙ localFourierKernel ℓ ψ φ ≅ localFourierKernel ℓ ψ φ ⋙ tensorRight (W₀|_{T ×_k T'})
  ```
  where `W₀|_η` is the pullback along `puncturedEndToBase k .zero` and `W₀|_{T ×_k T'}` is
  `chartBaseLine (localFourierChart k) Λ W₀`: the local kernel of `C ⊗ W₀|_η` is the local kernel of
  `C` tensored with `W₀` (the projection formula for extension by zero along open immersions and
  the monoidality of pullback, Laumon (2.5.2)).
- `VanishingBaseLineTensorReductionStatement`: `VanishingBaseLineSystemStatement` and
  `UnramifiedStrictLineStatement` imply `VanishingBaseLineTensorStatement`, in the same universe.
- `LocalFourierBaseLineTensorReductionStatement`: `VanishingBaseLineSystemStatement`,
  `UnramifiedStrictLineStatement` and `LocalFourierKernelBaseLineStatement` imply
  `LocalFourierBaseLineTensorStatement`, in the same universe.

## Remarks

- The first statement asks for the maps of `S` without the generic-fibre comparisons: those do
  not enter `IsVanishingBaseLineSystem`, and they can be added afterwards from
  `NearbyGenericFibreComparisonStatement` (`VanishingCyclesMaps.isGenericCompatible_of` in
  `Langlands.Correspondence.Laumon.VanishingCyclesTriangleReduction`).
- `UnramifiedStrictLineStatement` quantifies over every prime `ℓ`, including the characteristic
  of `k`; `VanishingBaseLineTensorStatement` and `LocalFourierBaseLineTensorStatement` assume
  `ℓ ≠ char k`, and the implications apply `UnramifiedStrictLineStatement` only to those `ℓ`.
