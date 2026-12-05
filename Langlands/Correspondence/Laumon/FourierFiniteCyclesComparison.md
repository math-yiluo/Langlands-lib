# The finite Fourier comparison on the identity chart

Module `Langlands.Correspondence.Laumon.FourierFiniteCyclesComparison`, namespace
`Langlands.Henniart.Laumon`. It imports `FourierFiniteCyclesGeometry`,
`StrictTargetTraitStructure`, `VanishingCyclesAdicProperExchangeComponents`,
`VanishingCyclesProperExchangeTriangle` and `VanishingCyclesProperExchangeCoefficients` (all in
`Langlands.Correspondence.Laumon`).

## Notation

`k` is a finite field, `ℓ` a prime different from the characteristic of `k`, `Λ` the condensed
ring `Profinite.padicAlgClRingObj ℓ` of `ℚ̄_ℓ`, `ψ : k → ℚ̄_ℓ` an additive character, `κ` a field
over `k` and `a : κ`. `K` is a bounded constructible `Λ`-complex on the source line `A`. The
objects below are those of `Langlands.Correspondence.Laumon.FourierFiniteCycles`:
`finiteFourierChartKernel ℓ ψ a K` is the pullback of the shifted extended kernel `B_K[1]` to
the arithmetic finite chart `(D × A') ×_{A'} S_a`. `finiteFourierTraitRestrictionMap ℓ ψ κ a K`
is the trait restriction map of the transform `K'`. `finiteFourierTargetComparison ℓ ψ a K` is
its transport to the identity chart of the trait.

## Statements

- `boundedConstructible_finiteFourierStrictKernel`. The pullback of the chart kernel to the
  strict finite chart (`strictChartPullback`) is bounded constructible.
- `isIso_finiteFourierTargetComparison`. If the trait restriction map
  `finiteFourierTraitRestrictionMap ℓ ψ κ a K` is an isomorphism, so is the comparison
  `finiteFourierTargetComparison ℓ ψ a K` from the pullback of `K'` to the identity chart to
  the direct image along the strict finite chart map of the strict pullback of the kernel.

## Proofs

`boundedConstructible_finiteFourierStrictKernel`. The shifted extended kernel
`finiteFourierShiftedKernel ℓ ψ K` is bounded constructible: it is isomorphic, through the
shift-commutation isomorphism of the inclusion of bounded constructible complexes, to the shift
of a bounded constructible complex. Derived pullback along a morphism of schemes preserves bounded
constructibility (`boundedConstructible_leftDerivedUpperStar_obj_of_scheme`). It is applied
twice, along the projection to `D × A'` and along the strict chart projection.

`isIso_finiteFourierTargetComparison`. The comparison is a composite of seven maps. The structure
map `e` of the identity chart is an isomorphism (`isIso_strictChartStructure_id`). So `Le^*` is
an equivalence (`isEquivalence_leftDerivedUpperStar_of_isIso`), and the counit of
`Le^* ⊣ Re_*` is invertible. The other factors are components of isomorphisms (pullback and
direct-image compositors and an `eqToHom`), or `Le^*` applied to the trait restriction map,
invertible by hypothesis. The last factor is `Rc_*` of a pullback compositor
(`Functor.map_isIso` and `NatIso.hom_app_isIso`).
