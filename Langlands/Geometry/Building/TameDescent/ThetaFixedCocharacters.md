# Cocharacters detected by short fixed steps and characters

The three results have different scopes. The first holds over an arbitrary
base scheme. The second holds for building data
`B : IntegerValuationBuildingData v H` over an arbitrary field `k` with an
integer-valued valuation `v`. The third concerns the building over
`K = F^ur`, the actual field `inertiaFixedField F` of a nonarchimedean local
field `F`, with `B : MaximalUnramified.BuildingData F H`.

`IsSplitTorus.hom_ext_of_cocharacters` shows that two homomorphisms of
commutative group schemes out of a split torus agree when they agree after
precomposition with every cocharacter. The proof writes the identity of the
torus as a sum of coordinate projections followed by coordinate cocharacters.

`IntegerValuationBuildingData.cocharacter_eq_of_direction_eq_of_characters`
takes two cocharacters `ν, ν'` of the chart torus `B.S` with the same
direction in the reduced apartment. If every rational character of `H`
takes the same values on `ν ≫ B.i` and `ν' ≫ B.i`, then `ν = ν'`. Equal
directions mean that `ν - ν'` pairs trivially with every relative root, so
`ν - ν'` is central (`rootAnnihilatorCentrality`). Central cocharacters are
the cocharacters of the split component `A` of `H`
(`range_cocharacterMapInt_eq_centralCocharacters`). Rational characters of
`H` restrict to a finite-index sublattice of the characters of `A`
(`characterRestriction`). Hence the evaluation map
`Cartan.restrictionEvaluationEquiv` sends `1 ⊗ w` to zero for the
cocharacter `w` of `A` with image `ν - ν'`. It is injective, and so is
`w ↦ 1 ⊗ w` (`cocharacter_tmul_injective`), so `w = 0`.

`IsThetaBuildingAction.torusHom_eq_of_fixed_steps` works over `K = F^ur`.
It considers a group `Θ` acting on `H` by `θ`, a chart action `ρ` along `θ`
on the reduced building of `B`, an element `t`, and two maps
`f, f' : S ⟶ B.S` from a split `K`-torus. Suppose:

- `f' ≫ B.i ≫ Int(g)` is the transform of `f ≫ B.i ≫ Int(g)` by `θ t`;
- `f ≫ B.i ≫ Int(g)` equals `i ≫ Int(q)` for a map `i : S → H` fixed by
  `θ t`;
- the point `g · a` is fixed by `ρ t`, and for every cocharacter `ν` of `S`
  some step `ε · (ν ≫ f) + a` with `0 < ε ≤ 1` has a fixed image.

Then `f' = f`. Evaluating `-ν` at an element of order one translates `g · a`
in the direction of `ν ≫ f`. Equivariance and
`map_translatedApartmentMap_lineMap` send the segment in this direction to
the segment in the direction of `ν ≫ f'`. The fixed short step therefore
gives equal directions. Rational characters are invariant under inner
automorphisms. Since `i` is fixed by `θ t`, they take equal values on the two
maps. The previous theorem gives `ν ≫ f = ν ≫ f'` for every `ν`.

This gives a reduced-apartment formulation of the direction argument in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §12.3.1(2),
pp. 443–444.
