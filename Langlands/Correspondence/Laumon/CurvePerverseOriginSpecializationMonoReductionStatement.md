# Specialization at the origin from the vanishing-cycle degree

The module `Langlands.Correspondence.Laumon.CurvePerverseOriginSpecializationMonoReductionStatement`
states one proposition, an implication between two propositions already stated elsewhere, and
proves nothing.

The notation is that of `CurvePerverseOriginGenericConeInputs` and its Markdown page. `k` is a
finite field, `ℓ ≠ char k` a prime, `Λ = Profinite.padicAlgClRingObj ℓ`, and `K` a bounded
constructible complex on the affine line `A = (fourierLine k).left` with coefficients `Λ` whose
Weil realization is curve-perverse. `T = endTrait k .zero` is the henselian trait of `A` at the
origin, with generic point `η`, generic immersion `j = puncturedEndToTrait k .zero` and rational
closed point `i`. `K_T = localFourierOriginRestriction ℓ K` is the derived pullback of `K` along
`endTraitToChart k .zero`, and for a proof `h` that `traitSectionsRestriction Λ K_T` is invertible,
`s = traitSpecializationMap Λ K_T h` is the specialization map.

## Statement

| Declaration | Content | Source |
| --- | --- | --- |
| `CurvePerverseOriginSpecializationMonoReductionStatement` | `PerverseFiniteTraitVanishingDegreeStatement` implies `CurvePerverseOriginSpecializationMonoStatement`, both in the same universe `u` | Laumon 1987, (2.3.2), printed pp. 159–160 |

The two propositions are:

- `PerverseFiniteTraitVanishingDegreeStatement` (module `FourierFiniteCyclesReductionStatement`):
  for every finite extension `κ` of `k` and `a ∈ κ`, the stalk at the geometric closed point of
  the identity-chart vanishing cycles of the pullback of `K` to the henselian trait at `a`
  (`finiteFourierTargetTrait k κ a`) has cohomology zero in every degree `n ≠ −1`.
- `CurvePerverseOriginSpecializationMonoStatement` (module `CurvePerverseOriginGenericConeInputs`):
  for every `h` as above, `H^{−1}(Lj^* s)` is a monomorphism of module objects on `η`.

The source is G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), 131–210. Page numbers are those printed on the
pages.

## Notes on the statement

**The mathematics.** In (2.3.2) Laumon uses, at a closed point `s` of a curve, the distinguished
triangle `sp^*(K | s) → K | T_η̄ → RΦ(K) →`, whose first map is the specialization map from the
closed stalk to the geometric generic stalk. Its long exact cohomology sequence contains
`H^{−2}(RΦ K) → H^{−1}(K_s̄) → H^{−1}(K_η̄)`. When the vanishing-cycle stalk is concentrated in
degree `−1`, the first term vanishes and the specialization map is injective on `H^{−1}`.

**The arithmetic form.** `PerverseFiniteTraitVanishingDegreeStatement` is applied with `κ = k` and
`a = 0`. The trait `finiteFourierTargetTrait k k 0` is the origin end trait
`endTraitToChart k .zero`, and its geometric closed point is `traitStrictClosedPoint`. The
injectivity in `CurvePerverseOriginSpecializationMonoStatement` is a statement about the generic
cone of `s` on `η`: `H^{−1}(Lj^* s)` is a monomorphism when `H^{−2}` of the generic cone
`Lj^*(cone s)` vanishes, by the long exact cohomology sequence of the image under `Lj^*` of the
cone triangle of `s`. The degree `−2` cohomology of the generic cone is in turn read off from the vanishing-cycle stalk at
the geometric closed point, through the comparison of the generic cone with the vanishing cycles
on the strict trait and the geometric generic fibre.

**Universe.** Both propositions are taken in the same universe `u`, the universe of the finite
field `k`.
