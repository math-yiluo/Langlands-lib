# Additivity and scalars of the identifications at `∞'`

Module `Langlands.Correspondence.Laumon.InfiniteFourierGenericSectionsLinear`. It contains
auxiliary lemmas only; it states no result of the literature. The generic monodromy at `∞'`
of a Fourier transform and the stalk of its nearby cycles are both identified with
morphisms `Lπ^*(Λ[-n]) ⟶ P` through several maps (modules `SchemeSectionsHom`,
`TraitNearbySectionsHom`, `InfiniteFourierGenericSectionsHom`). This module shows that these
maps are additive and commute with the precomposition by the pullback `Lπ^*(m)` of an
endomorphism `m` of `Λ[-n]` on `Spec ℤ`. It also restates the stalk equivariance of
`genericToNearbyStalkHom` on the cohomology of the stalk.

## Setting

`Λ` is a commutative condensed ring and `specZUnitShift Λ n = Λ[-n]` on `Spec ℤ`. For a
scheme `Y`, `schemeSectionsUnit Λ Y n = Lπ_Y^*(Λ[-n])`. `traitNearbyModel ι f` is the
model of a strict trait chart `f : X ⟶ Spec A` with special fibre
`strictChartSpecial ι f`, geometric generic fibre `generic` and maps `i`, `j`, `ε`
(module `Traits`); `B` is a complex on `X`.

## Restriction and lifting

- `schemeSectionsCounit_add`, `schemeSectionsLift_add`: the counit `schemeSectionsCounit`
  of `Lj^* ⊣ Rj_*` on morphisms out of `Lπ^*(Λ[-n])` is additive (from
  `schemeSectionsRestrict_add`), hence so is its inverse `schemeSectionsLift` (by
  `schemeSectionsCounit_injective` and `schemeSectionsCounit_lift`).

## The nearby cycles

- `genericToNearbyHom_add`, `genericToNearbyHom_precomp`: the map `genericToNearbyHom`
  from morphisms on the geometric generic fibre to morphisms into the nearby cycles
  `chartNearbyCycles Λ ι f B` is additive and commutes with precomposition by `Lπ^*(m)`.
  It is the restriction along `i` of the lift along `j`, and both steps have these
  properties (`schemeSectionsLift_add`, `schemeSectionsRestrict_add`,
  `schemeSectionsLift_precomp`, `schemeSectionsRestrict_precomp`).
- `genericToNearbyStalkHom_add`, `genericToNearbyStalkHom_precomp`: the same for its
  restriction `genericToNearbyStalkHom` to a point `x : Spec F ⟶ strictChartSpecial ι f`.
- `comp_map_comp_of_eq`: in any categories, `g = g'` gives
  `p ≫ F.map g ≫ q = p ≫ F.map g' ≫ q`.
- `pointSectionsHomEquiv_symm_genericToNearbyStalkHom_action`: let `σ` be an element of
  the Galois group of `endGenericClosure k` over `endField k` fixing `ι`, and let `τ` be an
  endomorphism of `F` with `x ≫ s_σ = Spec τ ≫ x`. Through the inverse of
  `pointSectionsHomEquiv`, which identifies morphisms `Lπ^*(Λ[-n]) ⟶ Lx^* C` with the
  stalk cohomology, `genericToNearbyStalkHom` carries the action
  `w ↦ (w restricted along g_σ) ≫ e_σ` on the geometric generic fibre to the stalk action
  `Hⁿ(pointStalkAction … σ …)` of the nearby cycles. It combines
  `genericToNearbyStalkHom_action` (module `TraitNearbySectionsHom`) with
  `pointSectionsHomEquiv_pointStalkAction` (module `PointStalkHom`).

## The strict generic point of the identity chart

For the identity chart of the henselian trait of `endRing k` and a morphism
`b : Spec (endRing k) ⟶ X₀`, `genericToStrictGenericHom_add` and
`genericToStrictGenericHom_precomp` show that `genericToStrictGenericHom` (module
`InfiniteFourierGenericSectionsHom`), the transport along
`finiteFourierTargetGenericFibreIso` of the composite with two composition isomorphisms,
is additive and commutes with precomposition by `Lπ^*(m)` (from
`schemeSectionsTransport_add` and `schemeSectionsTransport_precomp` of the module
`FieldSectionsMonodromyLinear`).

## Scalars on the stalk cohomology

`pointSectionsHomEquiv_symm_precomp`: on a point `Spec F`, the inverse of
`pointSectionsHomEquiv` carries precomposition with `Lπ^*` of the multiplication by
`a ∈ Γ Λ` on `Λ[-n]` to the multiplication by `a`. It is a rearrangement of
`pointSectionsHomEquiv_smul` (module `PointStalkHom`).

## The Fourier transform

For `Λ = ℚ̄_ℓ`, a finite field `k`, an additive character `ψ` and a complex `K` on the
affine line, `strictGenericToFourierHom_add` and `strictGenericToFourierHom_precomp` show
that `strictGenericToFourierHom` (composition with `L(j ≫ g)^* C ≅ Lj^* Lg^* C` and the
generic restriction isomorphism `infiniteFourierGenericRestrictionIso`) is additive and
commutes with precomposition by any endomorphism of `Lπ^*(Λ[-n])`.

## Proofs

The statements on `genericToNearbyHom`, `genericToNearbyStalkHom`,
`genericToStrictGenericHom` and `strictGenericToFourierHom` are first proved for the
explicit composite of morphisms, as a chain of equalities built from `congrArg`,
`Preadditive.add_comp`, `Category.assoc` and the lemmas named above. The chain is then
matched with the statement for the named map with `exact_opaque` (module
`Langlands.Tactic.ExactOpaque`). The kernel checks this conversion with
`pullbackSquareComparison`, `derivedUpperStarLowerStarAdjunction` and
`leftDerivedUpperStarCompOfEq` kept opaque, and for the Fourier transform also
`compactifiedArithmeticFourier`, `boundedConstructibleArithmeticFourier` and
`infiniteFourierGenericRestrictionIso`. The equivariance on the stalk cohomology is proved
the same way in its general form, where the chain needs no conversion, and closed with
`AddEquiv.symm_apply_eq`.
