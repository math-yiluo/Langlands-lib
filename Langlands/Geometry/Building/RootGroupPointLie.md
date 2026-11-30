# The point-to-Lie map of a root group without higher roots

Lean module: `Langlands.Geometry.Building.RootGroupPointLie`.

Let `P : ParahoricBuildingData G` over a nonarchimedean local field `F` and `a` a relative root
of `P` without higher multiples among the relative roots (`HasNoHigherRoots P.i a`). The root group
`U_a` is then a vector group with a linear action of the split torus (Borel–Tits, *Groupes
réductifs*, 1965, 3.17; Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, 2023, §2.9), so
its rational points are identified with its Lie algebra. This module defines the resulting map
`θ : G(F) → Lie(G)`, proves it additive and injective on `U_a(F)`, and reduces the root-block
isomorphism for roots whose double is not a root to the identity `Lie(𝒰_ψ) = θ(𝒰_ψ(𝒪))` for the
chosen root models `𝒰_ψ` (KP §C.2.2 and §C.5.4). The constructions are internal.

## Definitions

- `rationalAffinePointsEquiv U : rationalPoints U ≃* Lie.AffinePoints U k`: rational points as
  points with coefficients in `k` (precomposition with `ringTestSelfIso k`).
- `rootGroupWeightCoordinates α hhigh`: weight vector coordinates on the chosen root group
  `P.rootGroupScheme α`, from `weightVectorCoordinatesOfNoHigherRoots`.
- `rootGroupPointLie α hhigh : Additive (rationalPoints (P.rootGroupScheme α)) ≃+ GenericLie 𝒪[F] (P.rootGroupScheme α)`:
  the point-to-Lie comparison `vectorPointLieEquiv` of these coordinates.
- `rootPointLie α hhigh : G(F) → GenericLie 𝒪[F] G`: on the image of `P.rootGroupInclusion α` it
  is `rootGroupPointLie` followed by the differential of the inclusion, and `0` elsewhere.
- `RootModelLieImage hU hP ψ hhigh`: the proposition that the Lie lattice of the root model
  `P.affineRootModel hU hP ψ` is the image of its integral points under `rootGroupPointLie`.

## Results

- `relativeRoot_ne_zero`, `mem_rootGroupPoints_iff_exists` (the rational points of `U_a` are the
  image of the representative), `rationalPoints_map_rootGroupInclusion_injective` and
  `genericLie_map_rootGroupInclusion_injective` (the representative is a monomorphism, so it is
  injective on points and on tangent vectors).
- `rootPointLie_map`, `rootPointLie_mul` (additivity on `U_a(F)`) and `rootPointLie_injOn`.
- `affineRootModelLie_eq_image`: under `RootModelLieImage`, the lattice
  `affineRootModelLie hU hP ψ` is `θ(U_ψ)`, by `affineRootModel_integralPoints`.
- `hasNoHigherRoots_of_double_not_mem`: if `2a` is not a relative root, `a` has no higher
  multiples among the relative roots (the relative roots form a root system,
  `relativeRootSystem`, and `eq_one_of_nsmul_mem_of_two_not_mem`).
- `rootBlock_hasMoyPrasadQuotientIso_of_rootModelLieImage hZ hU hOrder hP x α h2a hKL r s`: if
  `2a` is not a relative root and `RootModelLieImage` holds for every affine root with
  derivative `a`, then `HasMoyPrasadQuotientIso` holds for the root blocks of `P` and of
  `P.lieFiltrationData hZ hU hOrder hP` at any depths `r, s`. For `r ≤ s` this is the
  isomorphism of the root-block quotients at depths `r` and `s`. For `r > s` the proposition,
  which intersects each denominator with its numerator, compares two trivial quotients. This is
  `rootBlock_hasMoyPrasadQuotientIso_of_additiveCoordinate` applied to `rootPointLie`.
