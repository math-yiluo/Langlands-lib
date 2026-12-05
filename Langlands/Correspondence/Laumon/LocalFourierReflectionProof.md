# Simultaneous negation of both coordinates: the proof

`Langlands.Henniart.Laumon.localFourierReflection` proves
`LocalFourierReflectionStatement` (module
`Langlands.Correspondence.Laumon.LocalFourierBaseChange`). The statement is
the compatibility of the local Fourier transforms with simultaneous negation of
both coordinates. Laumon (1987), printed p. 163, names the reflection
`a : T → T`, `π ↦ −π`, of the end trait. The compatibility follows from the
three phase kernels of (2.4.1)–(2.4.2.3), printed pp. 162–163. On the three
phase opens the coordinates `t/t'`, `t'/t` and `1/(tt')` of these kernels are
invariant under `(t, t') ↦ (−t, −t')`, and the Artin–Schreier kernel `Lψ(xx')`
is invariant under `(x, x') ↦ (−x, −x')`. So pulling a local kernel back along
the simultaneous negation `ν × ν` gives the local kernel of the pulled-back
input, and the transport of vanishing-cycles stalks along `ν × ν` identifies
the transforms.

Laumon's (2.5.6), printed p. 169, is a different statement, which is not
proved here: the inversion isomorphisms `a^* F_rev(F(V))(1) ≅ V`, for example
`a^* F^(∞',0)(F^(0,∞')(V))(1) ≅ V`, where the reverse transform `F_rev`
exchanges the roles of the traits `T` and `T'` and reverses the phase. Laumon
derives them from the involutivity of the Fourier–Deligne transform and the
stationary-phase identifications.

## The compatible system

`exists_isSystem_chartConeSystem` constructs, for any chart
`f : X → Spec(endRing k)` over the end trait, maps `S` on the chosen vanishing
cycles that form a system (`VanishingCyclesMaps.IsSystem`). Its maps `Φ(v)` are
the transports `transportMap` from the functorial cones of specialization
`chartSpecializationCone`. Its arithmetic actions are the transports
`transportHom` of the third components of `chartActTriangle`.

- The maps, actions and coefficient changes are those of `chartConeSystem`,
  built with `chartConeCoefficient` and `strictTraitGenericPointsWeaklyEtale`.
- The comparison with the algebraic generic fibre is the third component of a
  morphism from `chartVanishingTriangle` to `algebraicChartVanishingTriangle`
  with first component the identity and second component
  `nearbyGenericFibreComparison`. Such a morphism exists by
  `exists_chartVanishingTriangle_hom_algebraic` and
  `chartSpecialization_comp_nearbyGenericFibreComparison`.
- Functoriality, equivariance and coefficient compatibility come from
  `chartConeSystem` (`toMaps_isFunctorial`, `toMaps_isEquivariant`,
  `toMaps_isCoefficientCompatible`). Compatibility with the generic fibre
  follows from `VanishingCyclesMaps.isGenericCompatible_of`.

The two formulas for `Φ(v)` and for the actions hold by definition.

## The theorem

Fix the data of the published statement:

- a finite field `k` and a prime `ℓ` different from the characteristic of `k`;
- an additive character `ψ : k → Q̄_ℓ` (`AddChar k (PadicAlgCl ℓ)`);
- a ring automorphism `ν` of the end ring that fixes the constants `k`
  (`hνc`) and sends the uniformizer `t` to `−t`;
- its extension `νF` to the end field, agreeing with `ν` on the end ring;
- ring endomorphisms `νs` of the strict ring, `νK` of its fraction field
  `K^nr`, `νΩ` of the separable generic closure and `τ` of the strict residue
  ring, compatible with `ν` and with each other through the structure maps
  (`hs`, `hK`, `hΩ`, `hτ`), with `νK` also compatible with `νF` on `K^nr`.

Then:

1. The system `T` of the statement is the one from
   `exists_isSystem_chartConeSystem` for the chart `localFourierChart k` of
   `T ×_k T' → T'`.
2. For each phase `φ`, the natural identification `κ` comes from
   `nonempty_localFourierKernel_negIso` (module
   `Langlands.Correspondence.Laumon.LocalFourierKernelNegation`).
3. The extensions of `ν` are bijective (module
   `Langlands.Correspondence.Laumon.TraitEndRingBijective`):
   - `νs` by `bijective_strict_of_compatible`;
   - `νK` by `bijective_unramified_of_compatible`;
   - `νΩ` by `bijective_genericClosure_of_compatible`;
   - `τ` by `bijective_residue_of_compatible`, which uses `ν t = −t`.
4. So `ν × ν`, the induced endomorphism of the strict chart and that of its
   geometric generic fibre are isomorphisms (module
   `Langlands.Correspondence.Laumon.TraitEndIsomorphisms`).
5. `isChartTraitTransport_of_cone` (module
   `Langlands.Correspondence.Laumon.TraitEndChartTransport`) gives
   `IsChartTraitTransport` for the family of local kernels of `V` and of
   `νF^* V`, with the maps `κ`. Its weak-étaleness hypothesis is supplied by the
   Library theorem `strictTraitGenericPointsWeaklyEtale`, the bijectivity of
   `τ` by step 3, the two scheme isomorphisms by step 4, and functoriality of
   the system by `exists_isSystem_chartConeSystem`. Its hypotheses on `Φ(v)` and
   on the actions are the two formulas of `exists_isSystem_chartConeSystem`.

## Supporting modules

The proof uses the following modules in addition to those above:

- `Langlands.FieldTheory.SemilinearSeparableClosure`
- `Langlands.CategoryTheory.FunctorialConeExchangeChange`
- `Langlands.Correspondence.Laumon.ChartModelConeExchange`
- `Langlands.Correspondence.Laumon.TraitEndExchangeTriangle`
- `Langlands.Correspondence.Laumon.SpecialStalkTransportLaws`
- `Langlands.Correspondence.Laumon.SpecialStalkIntertwining`
- `Langlands.Correspondence.Laumon.ChartModelGaloisIntertwining`
- `Langlands.Correspondence.Laumon.TraitEndGaloisSquares`
- `Langlands.Correspondence.Laumon.TraitEndStalkTransport`
- `Langlands.Tactic.ExactModProofsLenient`
- `Langlands.Tactic.ExactOpaque`
