# The comparison of stalks at the origin of the chart at `∞'`

Module `Langlands.Correspondence.Laumon.LocalFourierOriginStalkMap`. It imports
`OriginPhaseVanishing`.

## Setting

Fix a finite field `k`, a prime `ℓ ≠ char k` and an additive character `ψ`, with `Λ` the
coefficient ring object `Profinite.padicAlgClRingObj ℓ`. Write `T₀` for the henselian trait at the
origin of the affine line, `η₀` for its generic point and `j₀ : η₀ ⟶ T₀` for the open immersion. The
phase is `(0, ∞')` (`LocalFourierPhase.zeroInfinity`). The global chart is
`LocalFourierPhase.globalChart k .zeroInfinity`, and the local chart is `localFourierChart k`
(module `LocalFourierComparison`).

## Definitions

- `localFourierOriginStalkMapOf ℓ ψ K V Θ`. Here `K` is a bounded constructible complex on the
  affine line and `V` is a lisse sheaf on `η₀`. `Θ` is a morphism from the pullback, along the
  strict special chart map, of the global vanishing cycles `localFourierGlobalVanishingCycles` of
  `K` to the vanishing cycles of the transformed kernel of `j₀! V`, shifted by `[2]`. The result is
  a map from degree `-1` of the stalk of the global vanishing cycles at `(0, ∞')`
  (`pointStalkCohomology`) to the stalk `F^(0,∞')(V)` (`localFourierZeroInfinity ℓ ψ V`). It is the
  degree `-1` cohomology of the stalk of `Θ` at the closed point, preceded by the comparison
  `leftDerivedUpperStarCompOfEq` of the two pullbacks to that point. It is followed by the stalk
  shift isomorphism `pointStalkShiftIso` and the degree shift `H⁻¹(C[2]) ≅ H¹(C)` of
  `homologyFunctor`.
- `localFourierOriginStalkMap ℓ ψ T bc K V q t θ` is `localFourierOriginStalkMapOf` applied to
  the chart comparison `localFourierChartComparison ℓ ψ .zeroInfinity T bc K q t θ` of Laumon's
  Lemme (2.4.2.1) (Laumon 1987, printed p. 162). Here `q : K|_{T₀}[-1] ⟶ j₀! V` is a morphism, `t`
  is a chart exchange and `θ` is a shift comparison of vanishing cycles. When `q` is the shifted
  specialization quotient, this is the map `d` of `IsLocalFourierOriginPhase`.

## Triangle lemmas

These lemmas are used to show that `localFourierOriginStalkMap` is an isomorphism when the cone
of `q` is pulled back from `Spec k`, that is, when there is a distinguished triangle
`Lb^* P ⟶ K|_{T₀}[-1] ⟶ j₀! V ⟶ Lb^* P[1]` with second arrow `q`, where `b : T₀ ⟶ Spec k` is the
structure map.

- `isIso_map_mor₁_of_isZero_obj₃`: a triangulated functor that vanishes on the third vertex of a
  distinguished triangle sends its first morphism to an isomorphism.
- `isZero_closedPoint_zeroExtension`: the closed fibre `Li^*` of an extension by zero `j₀! W`
  vanishes.
- `isIso_closedPoint_map_of_triangle`: for a distinguished triangle `X ⟶ Y ⟶ j₀! W ⟶ X[1]`, the
  closed fibre of the first arrow is an isomorphism.
- `pulledBackClosedFibreIso`: for a distinguished triangle `Lb^* P ⟶ Y ⟶ j₀! W ⟶ Lb^* P[1]`, the
  first arrow identifies `Lb^* P` with `Lb^* Li^* Y`, because `Li^*` kills `j₀! W` and
  `Li^* Lb^* ≅ 𝟭`.
- `isZero_map_pulledBack_of_closedPullback`: a functor that vanishes on `(Lb^* Li^* Y')[-1]`
  vanishes on the first vertex `Lb^* P` of a distinguished triangle
  `Lb^* P ⟶ Y'[-1] ⟶ j₀! W ⟶ Lb^* P[1]`.
- `isIso_map_map_quotient_of_isZero`: suppose `q` is the second arrow of a distinguished triangle
  and the composite of triangulated functors `xs ∘ G ∘ L(pr)^* ∘ [2] ∘ TK` vanishes on its first
  vertex. Then the image of `q` under this composite is an isomorphism. Here `TK` is the strict
  local kernel `localFourierTraitKernel`.
- `originConstantSourceRestrictionIso`: the restriction to `T₀` of the constant complex on the
  fibre of `K` at the origin is the closed-fibre pullback of `K|_{T₀}`. It is the inverse of
  `originConstantRestrictionIso`.
- `isIso_map_map_localFourierStrictKernelIso_of_pulledBack`: for a triangle as above with second
  arrow `q`, consider triangulated functors `xs ∘ G` that vanish on the pullback of the strict
  global kernel of the constant complex `originConstantComplex K`. They send the kernel
  identification `localFourierStrictKernelIso bc K q` to an isomorphism.

## Proofs

- `isIso_map_mor₁_of_isZero_obj₃` applies `Triangle.isZero₃_iff_isIso₁` to the image of the
  triangle, which is distinguished because the functor is triangulated.
- `isZero_closedPoint_zeroExtension` is
  `isZero_leftDerivedUpperStar_obj_openImmersionLowerShriek_of_disjoint`: the closed point and the
  punctured trait are disjoint.
- `isIso_closedPoint_map_of_triangle` combines the previous two lemmas.
- `pulledBackClosedFibreIso` is `Lb^*` applied to the inverse of `traitClosedPullbackIso`
  (`Li^* Lb^* P ≅ P`), followed by the isomorphism `Li^*(a)`.
- `isZero_map_pulledBack_of_closedPullback` transports the hypothesis along
  `pulledBackClosedFibreIso` and the shift.
- `isIso_map_map_quotient_of_isZero` makes `TK` and the transform-kernel functor triangulated and
  applies `isIso_map_mor₂_of_isZero` to the image of the triangle.
- `isIso_map_map_localFourierStrictKernelIso_of_pulledBack` chains
  `isIso_map_map_localFourierStrictKernelIso`, `isIso_map_map_quotient_of_isZero` and
  `isZero_map_pulledBack_of_closedPullback`. It then closes with
  `isZero_map_map_of_localFourierStrictKernelIso` for `originConstantComplex ℓ K`, transported
  along `originConstantSourceRestrictionIso`.
