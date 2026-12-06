# Proof that the generic monodromy at the origin of the dual line is the nearby stalk, naturally

Module `Langlands.Correspondence.Laumon.FiniteTargetOriginMonodromyProof`. It imports
`FiniteTargetOriginGenericSections` and the tactic module `Langlands.Tactic.OpaqueElaboration`.

## Result

`finiteTargetOriginMonodromy : FiniteTargetOriginMonodromyStatement.{u}`. The statement is in
the module `LocalFourierFiniteTargetPhaseInputs`. For a finite field `k`, a prime `ℓ ≠ char k` and
an integer `n`, it asks for `ℚ̄_ℓ`-linear isomorphisms `θ M`, one for each bounded constructible
complex `M` on the line, from the monodromy representation of `(𝓗ⁿ M)|η₀` on the punctured trait
at the origin to degree `n` of the stalk at `s̄` of the nearby cycles of `M|_{S₀}` on the identity
chart of the henselian trait `S₀` at the origin. The `θ M` must intertwine the monodromy action
with the arithmetic action `rationalPointStalkAction` of `nearbyCyclesAction`, and be natural in
`M`: `θ M'` of the stalk map of `(𝓗ⁿ g)|η₀` is the map of nearby stalks induced by `g`
(`finiteTargetNearbyStalkMap ℓ g`) applied to `θ M`. This is SGA 7 XIII (2.1.4) for the identity
of a henselian trait, as used by Laumon 1987, (2.3.2).

## Proof

The isomorphism is `finiteTargetMonodromyEquiv ℓ M n` of `FiniteTargetOriginGenericSections`. It
is built from two bijective parametrizations by the group of morphisms on the geometric generic
fibre: `finiteTargetGenericMonodromyHom` to the field monodromy and `finiteTargetGenericStalkHom`
to the nearby stalk. Its equivariance is
`isLocalFourierStalkIdentification_finiteTargetMonodromyEquiv`. For naturality:

- `pointSectionsHomEquiv_symm_comp`: for a morphism `h : P ⟶ P'` of complexes on a point
  `Spec F`, the inverse of `pointSectionsHomEquiv` carries `z ≫ h` to the image of its value at
  `z` under the map induced by `h` on degree-`n` stalk cohomology (`pointComplexMap`). This is
  `pointSectionsHomEquiv_pointComplexMap` (module `PointUnitScalarProof`) read backwards.
- `localFourierStalkScalars_map_hom_apply`: restricting scalars from `Γ(Λ)` to `ℚ̄_ℓ` does not
  change the underlying function (by `rfl`).
- `finiteTargetGenericStalkHom_comp_map`: `finiteTargetGenericStalkHom` carries the action
  `finiteTargetGenericMap ℓ g n` of `g : M ⟶ M'` on the geometric generic fibre to the map of
  nearby stalks induced by `g`. The proof applies `genericToNearbyStalkHom_natural` (module
  `TraitNearbySectionsNatural`) to the restriction of `g` to `S₀`, then the inverse of
  `pointSectionsHomEquiv` and `pointSectionsHomEquiv_symm_comp`. The resulting identity is the
  goal after unfolding `finiteTargetNearbyStalkMap` and the abbreviations for the trait complex,
  the nearby cycles and the stalk cohomology. It is closed with the tactic
  `exact_opaque_unfolding`, which unfolds these abbreviations and abstracts the derived functors,
  `DerivedCategory.homologyFunctor`, `NearbyCyclesModel.nearbyCycles`, `genericToNearbyStalkHom`
  and `pointSectionsHomEquiv`, so that the comparison does not unfold derived functors.
- `finiteTargetMonodromyEquiv_natural`: `linearEquivOfBijectivePair_natural` applied with the
  common map `finiteTargetGenericMap ℓ g n` and the two naturality statements
  `finiteTargetGenericMonodromyHom_comp_map` and `finiteTargetGenericStalkHom_comp_map`.
- `finiteTargetOriginMonodromy`: the family `finiteTargetMonodromyEquiv ℓ M n` with these two
  properties.

## References

- P. Deligne, *Le formalisme des cycles évanescents*, in *Groupes de monodromie en géométrie
  algébrique (SGA 7 II)*, LNM 340 (1973), Exposé XIII, (2.1.4), printed p. 100.
- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), (2.3.2), printed p. 159.
