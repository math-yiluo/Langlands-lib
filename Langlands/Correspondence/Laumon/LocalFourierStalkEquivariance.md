# Inertia equivariance of local Fourier stalk maps

Laumon (1987), (2.5.1)–(2.5.3), pp. 165–167, uses the local Fourier
transforms as functors of representations of the local Galois group. The
maps they induce on stalks therefore commute with the action of inertia.
This module proves that commutation for the stalk maps
`localFourierStalkMap` of a compatible system of vanishing-cycles maps.

## Generic lemmas

- `functor_map_comm_of_comm`: a functor sends a morphism `m` with
  `a ≫ m = m ≫ b` to one with `F.map a ≫ F.map m = F.map m ≫ F.map b`.
- `comm_of_eq_of_comm` and `comm_of_comm_of_eq` replace the endomorphisms
  or the morphism in such a relation by equal ones.
- `leftDerivedUpperStarId_comp_eqToHom_comm`: let `s = 𝟙` be an
  endomorphism of a scheme, and let `m` satisfy `L(s)^* m ≫ b = a ≫ m`.
  Then `m` intertwines the endomorphisms `D ≅ L(𝟙)^* D = L(s)^* D ⟶ D`
  built from `a` and `b`. The proof substitutes `s = 𝟙` and uses
  naturality of `leftDerivedUpperStarId`.
- `pointSectionsCohomologyMap_comm` is the same relation after
  `pointSectionsCohomologyMap`.
  `pointSectionsCohomologyMap_eq_homology_pointComplexMap` writes
  `pointSectionsCohomologyMap` as the cohomology of `pointComplexMap`;
  it holds by definition.

## Stalks at the lift of a rational point

Fix complexes `C`, `C'` on the special fibre of a strict chart. Fix
actions `act`, `act'` of the Galois group on them, with
`act σ : L(s_σ)^* C ⟶ C`. For `σ` in inertia, `s_σ` is the identity
(`strictChartSpecialGalois_of_mem_fixingSubgroup`). The published lemma
`homology_rationalPointStalkAction_eq_of_mem_inertia` then writes the
action of `σ` on the stalk cohomology at the lift of a rational point.
It is the cohomology of the stalk of `C ≅ L(𝟙)^* C = L(s_σ)^* C ⟶ C`.
The module restates it in one fixed form, which holds up to proofs.

`homology_rationalPointStalkAction_comm_of_mem_inertia` follows. Let
`m : C ⟶ C'` satisfy `L(s_σ)^* m ≫ act' σ = act σ ≫ m`. Then the
cohomology of the stalk of `m` intertwines the actions of `σ` on the stalk
cohomology of `C` and of `C'`.
`homology_rationalPointStalkAction_comp_of_mem_inertia` is the same
statement with the cohomology of `pointComplexMap`.

## Local Fourier stalks

`localFourierStalkMap_eq` writes the local Fourier stalk map of
`g : A ⟶ B` as the map of point-section cohomology in degree one. It is
induced by the stalk of the vanishing-cycles map of the pulled-back
transformed kernel; this holds by definition. The maps of a compatible
system satisfy `VanishingCyclesMaps.IsEquivariant`, so they verify the
hypothesis on `m` above. This gives

- `localFourierStalkMap_inertia_equivariant`: for `σ` in the inertia
  group, `localFourierStalkMap` commutes with `localFourierStalkAction`;
- `localFourierStalkMap_wild_equivariant`: the same for `σ` in wild
  inertia, which is contained in inertia
  (`mem_fixingSubgroup_endUnramifiedField_of_mem_endWildInertia`).

## Implementation

Every equation is stated in one fixed form. The restated inertia lemma
is obtained from the published one with `exact_mod_proofs`. The equations
are then combined only through the substitution lemmas
`comm_of_eq_of_comm` and `comm_of_comm_of_eq`. This keeps Lean from
comparing large derived-category terms that are equal only by unfolding.
