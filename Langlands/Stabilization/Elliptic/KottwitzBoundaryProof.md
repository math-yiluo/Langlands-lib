# The connecting map for the regular elliptic Kottwitz group

The module `Langlands.Stabilization.Elliptic.KottwitzBoundaryProof` proves
`Langlands.Stabilization.Elliptic.KottwitzBoundaryStatement` (module
`Langlands.Stabilization.Elliptic.KottwitzBoundary`) as the theorem
`Langlands.Stabilization.Elliptic.kottwitzBoundary`. This covers the part of the exact
sequence on p. 395 of R. E. Kottwitz, *Stable trace formula: elliptic singular terms*,
Math. Ann. 275 (1986), from the Kottwitz group onwards: the connecting map into the
localization kernel of the dual centre, exactness at the Kottwitz group and at that
kernel, finiteness of both localization kernels, and the identity between the quotient
of orders and the ratio of relative Tamagawa factors `τ₁`.

The helper declarations are in the namespace
`Langlands.Stabilization.Elliptic.KottwitzBoundaryProof`. Throughout, `T` is the maximal
torus of the choice `a`, `T₁` is its preimage torus, `X = a.lattice K` and
`X₁ = a.scLattice K` are their cocharacter lattices over `K = AlgebraicClosure F`, and
`π = a.atChoice K` is the quotient of `X` by the coroot image.

## Coordinates

- `ev z g` is the value at `g` of a degree-one cocycle `z`, read from the cochain complex
  of locally constant cochains. `ev_add`, `ev_sub` and `ev_zero` say that it is additive
  in `z`. `ev_cocyclesMap` says that `ev` commutes with the map on cocycles induced by a
  continuous homomorphism and a morphism of coefficients. `map_cohomologyπ` says that the
  induced map on cohomology sends the class of `z` to the class of the image of `z`.
- `TorusPoints a` (`X →ₗ[ℤ] Additive ℂˣ`) and `CentrePoints a` (`π →ₗ[ℤ] Additive ℂˣ`)
  are the complex points of the dual torus and of the dual centre in additive
  coordinates. `addPoint` and `mulPoint` pass between multiplicative characters and these
  coordinates. `torusAct` and `centreAct` are the Galois actions of the representations
  `centreRep (torusAction a)` and `centreRep (centreAction a)`, with
  `torusAct a σ f x = f (torusAction a σ⁻¹ x)`.
- `incl` is the pullback along the projection `X → π`. It is injective (`incl_injective`)
  and Galois-equivariant (`incl_centreAct`), and it vanishes on the coroot image
  (`incl_coroot`). Conversely `descend` turns a point that vanishes on the coroot image
  into a point of the dual centre (`incl_descend`).
- `exists_lift`: every character of `X₁` is `toScDual a t` for some character `t` of
  `X`. The coroot map `X₁ → X` is injective (`AlgebraicFundamentalGroup.Choice.corootMap_injective`) and the
  additive group of `ℂˣ` is divisible, hence injective as a `ℤ`-module
  (`Module.Baer.of_divisible`). So the character extends along the coroot map.

## The connecting map

`IsBoundary a t z` says that `incl a (ev z σ) = σ(t) - t` for every `σ`, where
`σ(t) = torusAct a σ (addPoint a t)`.

- `coboundary_coroot`: if `toScDual a t` is Galois-fixed, then every `σ(t) - t` vanishes
  on the coroot image. The proof uses `AlgebraicFundamentalGroup.Choice.corootMap_galois`.
- `exists_isBoundary`: in that case the descended function `σ ↦ descend (σ(t) - t)` is
  locally constant and satisfies the crossed-homomorphism identity. Local constancy
  follows by `IsLocallyConstant.desc` through the injective map `incl`, because the orbit
  map of the smooth representation is locally constant (`isLocallyConstant_apply`). The
  identity is checked after applying `incl`. So it is a cocycle `z` with
  `IsBoundary a t z` (`exists_cocycles_one_of_crossedHom`).
- `class_eq`: if `toScDual a t = toScDual a s`, then `addPoint a t - addPoint a s`
  vanishes on the coroot image (`sub_coroot`). Its descent shows that the two boundary
  cocycles differ by a coboundary (`cohomologyπ_one_eq_zero_iff`), so they have the same
  class.
- `map_eq_zero` and `mem_kerOne`: let `d` be a local decomposition homomorphism. Suppose
  some lift `s` of `κ` is fixed by the local Galois group. Then the restricted boundary
  cocycle is the coboundary of the descent of `t - s`, so its local class vanishes. An
  element of `kottwitzGroup a` has such a lift at every finite place and at every real
  place (`Subgroup.mem_inf`, `Subgroup.mem_iInf`, `Subgroup.mem_map`). Hence the class
  lies in `kerOne (centreAction a) (centreAction_open a)` (`mem_absoluteSha`).
- `boundaryClass a κ` is the class of the boundary cocycle of a chosen lift.
  `boundaryClass_eq` says that any lift and any boundary cocycle of it give the same
  class. `boundary a` is the resulting map into `Multiplicative (CentreSha a)`. It is a
  homomorphism: `1` has the boundary cocycle `0`, and for lifts `t`, `s` of `κ`, `η` the
  sum of their boundary cocycles is a boundary cocycle of `t * s`.

## The assertions of the statement

- **Graph** (`boundary_iff`): `isBoundary_iff` rewrites `IsBoundary a t z` as the
  formula `l (a.projection K x) = ofMul (t (ofAdd (torusAction a σ⁻¹ x)) / t (ofAdd x))`
  of `HasKottwitzBoundary`, where `l = evC a z σ`. The forward direction uses the
  chosen lift. The converse is `boundaryClass_eq`.
- **Exactness at the Kottwitz group** (`range_eq_ker`). A globally fixed `s` has
  boundary cocycle `0` (`torusAct_fixed`). Conversely, suppose the class of the boundary
  cocycle `z` of a lift `t` vanishes, so `ev z σ = σ(w) - w` for some point `w` of the
  dual centre. Then `addPoint a t - incl a w` is Galois-fixed. Its restriction to `X₁`
  equals that of `t`, because `incl a w` vanishes on the coroot image. So `κ` is the
  image of a fixed point of the dual torus under `torusToKottwitz a`.
- **Exactness at the localization kernel** (`centreToTorusSha_eq_zero_iff`).
  `centreToTorusSha_boundaryClass`: the image of `boundaryClass a κ` in the cohomology
  of the dual torus is the class of `σ ↦ σ(t) - t`, so it is zero (`ev_centreToTorus`,
  `map_cohomologyπ`, `cohomologyπ_one_eq_zero_iff`). Conversely, let a class `c` in the
  localization kernel map to zero in the dual torus. Write `c` as the class of a cocycle
  `z` (surjectivity of `cohomologyπ`). Then `incl a (ev z σ) = σ(f) - f` for a point `f`
  of the dual torus. The restriction of `f` to `X₁` is Galois-fixed, because `incl`
  vanishes on the coroot image. At each finite or real place the local class of `z`
  vanishes. So `z` restricted to the local Galois group is the coboundary of a point
  `w_v` of the dual centre, and `f - incl a w_v` is a locally fixed lift
  (`mem_liftableAt`). The restriction of `f` therefore lies in `kottwitzGroup a`, and
  `boundaryClass_eq` identifies its image with `c`.
- **Finiteness**: both localization kernels are finite by
  `Langlands.Stabilization.Coefficient.kerOneFacts`. The character lattices are finitely
  generated by `IsSplitTorus.finite_cocharacterLattice` and
  `AlgebraicFundamentalGroup.Choice.atChoice_finite`.
- **The count**. `Langlands.Stabilization.Elliptic.kottwitzGroup_exact` gives finite
  component groups and homomorphisms `i` and `p`, with `i` injective, `i.range = p.ker`,
  and `p` agreeing with `torusToKottwitz a` on representatives. Since `component` is a
  quotient map, `p.range = (torusToKottwitz a).range`, which is `(boundary a).ker` by
  exactness. Write `δ = boundary a` and `j = centreToTorusSha a`. The local lemmas `card_eq_range_mul_ker` and
  `card_eq_range_mul_ker_add` (order = order of range × order of kernel) give
  - `|ker δ| · |Components (centreAction a)| = |Components (torusAction a)|`,
  - `|ker j| · |ker δ| = |kottwitzGroup a|`, using `|range δ| = |ker j|` from exactness
    at the localization kernel,
  - `|range j| · |ker j| = |CentreSha a|`,
  - `|TorusSha a ⧸ range j| · |range j| = |TorusSha a|`.

  Unfolding `tauOne` and clearing the nonzero denominators gives
  `|TorusSha a ⧸ range j| / |kottwitzGroup a| =
  tauOne (centreAction a) _ / tauOne (torusAction a) _`.
