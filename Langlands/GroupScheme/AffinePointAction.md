# Actions of affine group schemes from natural actions on algebra-valued points

Module `Langlands.GroupScheme.AffinePointAction`.

Let `H` and `G` be affine group schemes over a commutative ring `R`. An action of `H`
on `G` by group automorphisms (`AutomorphicAction H G`) can be built with
`AutomorphicAction.ofPoints` (module `Langlands.GroupScheme.VectorGroupQuotient`) from
an action on points over all test schemes `T → Spec R`. The action has to be natural in
`T`, unital, associative, and multiplicative in the acted-on point. For affine groups
it suffices to give such an action on points with values in `R`-algebras `B` only, that
is on `Lie.AffinePoints`. A morphism from any `T` to an affine scheme over `Spec R`
factors uniquely through the spectrum of the global sections of `T`. This module
carries out that reduction.

## Results

- `sections T`: the global sections of a test scheme `T`, as an `R`-algebra.
  `toSpec T : T → Spec (sections T)`: the canonical map, the unit of the adjunction
  `algΓAlgSpecAdjunction R`. `sectionsMap a`: the algebra map of global sections
  induced by `a : T' → T`. `toSpec_naturality` relates them.
- `toAffine G x`: a point `x : T → G` as a point of `G` with values in `sections T`,
  obtained from the adjunction and the coordinate presentation `Lie.coordinateIso G`.
  `toSpec_comp_toAffine`: `toSpec T ≫ toAffine G x = x`.
  `toSpec_comp_injective`: a point with values in `sections T` is determined by its
  composite with `toSpec T`, because the adjunction's hom-equivalence is injective and
  `Spec` is fully faithful. Hence `toAffine_eq_iff`: `toAffine G x = y` exactly when
  `toSpec T ≫ y = x`.
- `toAffine_comp`, `toAffine_one`, `toAffine_mul`: `toAffine` is natural in `T` and
  respects the group law.
- `counitMap B : B → sections (Spec B)` and `toSpec_comp_counitMap`, a triangle
  identity of the adjunction. `toAffine_affine`: for a point with values in an
  algebra `B`, `toAffine` is the image of the point under `counitMap B`.
- Fix a family `Φ_B : H(B) × G(B) → G(B)` over all `R`-algebras `B`, with these
  hypotheses: `hnat`, natural in `R`-algebra maps `B → B'`; `hone`, `Φ_B(1, g) = g`;
  `hmul`, `Φ_B(h h', g) = Φ_B(h, Φ_B(h', g))`; `hmulr`,
  `Φ_B(h, g g') = Φ_B(h, g) Φ_B(h, g')`. Then
  `pointAction T h g = toSpec T ≫ Φ_{sections T}(toAffine h, toAffine g)` is the action
  on `T`-points. `pointAction_naturality` gives its naturality in `T`, from `hnat`
  and `toAffine_comp`.
- `ofAffinePoints H G Φ hnat hone hmul hmulr : AutomorphicAction H G`: the action given
  by `AutomorphicAction.ofPoints` applied to `pointAction`. Its unit, associativity
  and multiplicativity follow from `hone`, `hmul` and `hmulr` through
  `toAffine_one`, `toAffine_mul` and `toAffine_pointAction`.
- `ofAffinePoints_act`: on points with values in an algebra `B`, the action is `Φ_B`.
  By `toAffine_affine` and `hnat`, the action on `B`-points is `Φ_B` composed with the
  algebra map `counitMap B`. The triangle identity `toSpec_comp_counitMap` cancels that
  map.
