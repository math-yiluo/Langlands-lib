# Vanishing at the closed pair for constant inputs, and isomorphism criteria

Module `Langlands.Correspondence.Laumon.OriginPhaseVanishing`. It collects the inputs of the
isomorphism part of the finite-origin phase (`localFourierOriginPhaseIso_of_inputs` in
`OriginPhaseIso`). The notation is that of `LocalFourierComparison` and
`LocalFourierOriginPhaseInputs`. `A` is the affine line, `π : A → Spec k` its structure map,
`T` the trait of `A` at the origin and `Λ = Profinite.padicAlgClRingObj ℓ`.

## Geometry and lisse inputs

| Declaration | Content |
| --- | --- |
| `localFourierGlobalStrictPoint_comp_source` | the image `x_g` of the closed pair in the special fibre of the global chart at `∞'`, followed by the map to the source projective line, is the closed point of `T` followed by the affine chart |
| `range_localFourierGlobalStrictPoint_subset` | hence `x_g` lies in the open `infiniteFourierLisseSpecialOpen k ⊤ = A × s̄_∞'` |
| `isAdicLisseSheaf_curveCohomologySheaf_fourierLineStructure` | for a bounded constructible `M` on `Spec k`, the cohomology sheaves of `π^* M` are lisse on all of `A` |
| `isZero_localFourierGlobalStrictPoint_vanishingCycles_upperStar` | for `ψ ≠ 1`, `InfiniteFourierLisseVanishingStatement` gives `Lx_g^*(Φ) = 0` for the global vanishing cycles `Φ` of the kernel of `π^* M` |

For the lisse lemma: `exists_isAdicLisseSheaf_curveCohomologySheaf` gives a nonempty open of
`Spec k` on which the cohomology sheaves of `M` are lisse. That open is all of `Spec k`, and
`curveCohomologySheafUpperStarIso` identifies the cohomology sheaves of `π^* M` with the pullbacks
of those of `M`. The vanishing lemma restricts the vanishing on `A × s̄_∞'` to `x_g` with
`isZero_leftDerivedUpperStar_of_range_subset`.

## The constant complex

`affineOriginPoint k` is the origin `Spec k → A`, the closed point of `T` followed by
`endTraitToChart`. Then:
- `originStalkComplex ℓ K` is the restriction of `K` to it;
- `originConstantComplex ℓ K = π^*(originStalkComplex ℓ K)` is the constant complex with that
  fibre;
- `originConstantRestrictionIso ℓ K` identifies the restriction of the constant complex to `T`
  with `traitClosedPullback Λ K_T = Lb^* Li^* K_T`, the first vertex of the specialization
  triangle of `K_T`.

The identification consists of the comparisons `leftDerivedUpperStarCompOfEq` for
`endTraitToChart ≫ π = b` (`endTraitToChart_over`) and `leftDerivedUpperStarComp` for
`i ≫ endTraitToChart`.

## Triangulated-category lemmas

These are stated for arbitrary (pre)triangulated categories.
- `isIso_map_hom₃_of_exists`: a triangulated functor sends the third component of a morphism of
  distinguished triangles to an isomorphism if it does so for the first two (the five lemma).
- `isIso_map_mor₂_of_isZero`: a triangulated functor that vanishes on the first vertex of a
  distinguished triangle sends its second morphism to an isomorphism.
- `isZero_map_obj₂`: a triangulated functor that vanishes on the first and third vertices of a
  distinguished triangle vanishes on the second.
- `isIso_map_shift_mor₂_of_isZero`: `isIso_map_mor₂_of_isZero` for the composite
  `xs ∘ G ∘ pr ∘ [2] ∘ LFTK ∘ [-1]`, stated with nested maps.
- Small lemmas on isomorphisms under functors: `isIso_map_comp₃`, `isIso_map_map_map_app_comp`,
  `isIso_map_of_isIso`, `isIso_comp_of_isIso`, `isIso_iso_hom'`, `isIso_hom_app'`,
  `isZero_obj_of_isIso_map`, `isZero_obj_of_isIso_comp`.

In the lemmas on isomorphisms, the category structures are implicit arguments fixed by
unification.

## Isomorphism criteria for the kernel identification and the quotient

`localFourierStrictKernelIso bc K d` is a composite. It consists of two comparison isomorphisms
of pullbacks, the pullback along the strict chart projection `pr` of
`bc.app K ≫ LFTK(d)[2]`, and the shift comparison of `pr`. Here `LFTK` is
`localFourierTraitKernel`.

| Declaration | Content |
| --- | --- |
| `isIso_map_map_localFourierStrictKernelIso` | `xs(G(localFourierStrictKernelIso bc K d))` is an isomorphism if `xs(G(pr(LFTK(d)[2])))` is |
| `isIso_map_map_localFourierStrictKernelIso_origin` | the same for `d` defined on the shifted restriction `K_T[-1]` to the origin trait |
| `isIso_localFourierStrictKernelIso_id` | for `d = 𝟙` the identification is an isomorphism |
| `isZero_map_map_of_localFourierStrictKernelIso` | if `X ≅ R(K₁)` and `xs ∘ G` vanishes on the pullback of the strict global kernel of `K₁`, then `xs(G(pr(LFTK(X[-1])[2])))` vanishes |
| `isIso_map_map_originQuotient` | for the shifted specialization quotient `q` of `IsLocalFourierOriginPhase`, `xs(G(pr(LFTK(q)[2])))` is an isomorphism if `G`, `xs` are triangulated, the specialization triangle is distinguished, and `xs ∘ G ∘ pr ∘ [2] ∘ LFTK ∘ [-1]` vanishes on `Lb^* Li^* K_T` |

The proofs unfold the identification (or `q`), split the composite with `Functor.map_comp`, and
show that each factor is an isomorphism. For `isIso_map_map_originQuotient`, the factor of
the specialization quotient itself is handled by `isIso_map_shift_mor₂_of_isZero`. The functor
`LFTK` is triangulated because it is composed of a pullback, the derived tensor product with the
kernel and an extension by zero. The tensor product commutes with shifts
(`DerivedCategory.commShiftTensorRight`) and is triangulated
(`DerivedCategory.isTriangulated_tensorRight`).

The factor-by-factor form matters for elaboration. The Library composite carries the category
structures `compactInternalDerivedCategory` and `instCategoryDerivedCategory` in different
positions, and both the composite and the nested forms of its objects. Unifying it with a single
pattern for the whole composite makes the elaborator unfold the derived functors.
