# Polynomial coordinates on the rational points of a dynamic unipotent subgroup

All rings and schemes use one universe `u`. Let `F` be a field with a valuative
relation and valuation ring `𝒪 = 𝒪[F]`, `G` an affine group over `F`,
`M : IntegralModel 𝒪 F G` with `M.group` smooth over `𝒪`, and
`χ : Gm(Spec 𝒪) ⟶ M.group` a cocharacter with generic cocharacter
`λ = M.genericCocharacter χ`. Write `U = U_G(λ)` for the Library scheme
`Dynamic.Affine.unipotentScheme λ`, and `U_M(χ) = unipotentModel M χ` for its integral
model from `IntegralModel.DynamicUnipotent` (with group the Library scheme
`Dynamic.Affine.unipotentScheme χ` over `𝒪`). This module puts polynomial coordinates
over `𝒪` on `U(F)` and linear coordinates on the Lie algebra of `U`, and identifies the
integral structures of `M` in both coordinate systems.

## Coordinates of points of a corepresented group

In the namespace `Corepresented`, for a group functor `F` corepresented by `B` through
`e` and an `R`-algebra `S`, `modelCoordEquiv e S` identifies the `S`-points of
`groupScheme F e` with the `R`-algebra maps `B →ₐ[R] S` (full faithfulness of `algSpec`).
`modelCoordEquiv_eq_coord` identifies it with `coord e` after `affinePointsEquiv`, and
`modelCoordEquiv_apply` evaluates it through global sections.

## Homogeneous coordinates over `𝒪`

- `coordAlgebra M χ` is the coordinate algebra `B ⧸ unipotentIdeal` of `U_M(χ)`, where
  `B` is the coordinate algebra of `M.group` (`AffineCoordinates`).
- `smooth_coordinates`: `B` is smooth over `𝒪`.
- `exists_coordinates` (for `F` a nonarchimedean local field, so that `𝒪` is a Noetherian
  local domain): there are `n`, degrees `d : Fin n → ℕ`, and `y : Fin n → coordAlgebra M χ`
  with every `d i > 0`, every `y i` homogeneous of degree `d i` for the grading by `χ`, and
  `MvPolynomial.aeval y` bijective. This is
  `Corepresented.exists_homogeneous_unipotent_coordinates`.

From now on `y` is such a family with `hy : Function.Bijective (MvPolynomial.aeval y)`.

## Points

- `isAffine_unipotentScheme`: `U_G(ν)` is affine for every cocharacter `ν` of `G`, being
  closed in the affine `G`.
- `pointEquiv M χ hy : U(F) ≃ (Fin n → F)` sends a rational point to the values of `y` at
  the corresponding `F`-point of `U_M(χ)`: the generic identification of the model
  (`genericModelPointEquiv`), then `modelCoordEquiv`, then `polynomialPointEquiv hy F`.
  `pointEquiv_apply` expresses the `j`-th coordinate as the model coordinate
  (`coordinateAlgHom`) of the global section `y j`, and `coordinateAlgHom_eq_aeval` shows
  that the model coordinate of `aeval y q` is `aeval (pointEquiv x) q`.
- `mem_integralPoints_iff`: a rational point of `U` lies in `U_M(χ)(𝒪)` exactly when all its
  coordinates lie in `𝒪`. The integral points of a model are those whose model coordinates
  on a set of algebra generators are integral
  (`mem_integralPoints_iff_of_adjoin_eq_top`); the `y j` generate, and the algebra maps
  with integral values on `y` have integral values on everything.

Now let `F` be a nonarchimedean local field, with the canonical topology
`rationalPointTopology` on rational points.

- `continuous_pointEquiv`: each coordinate is a model coordinate, hence continuous
  (`continuous_coordinateAlgHom_apply`).
- `continuous_pointEquiv_symm`: rational points carry the topology induced by evaluation
  of all regular functions (`isEmbedding_rationalPointEvaluation`). The regular functions
  whose values at `pointEquiv.symm v` are continuous in `v` form a subalgebra. It contains
  the restricted generic coordinates of the model (each is the image of a polynomial in `y`,
  so its value is a polynomial over `𝒪` in `v`), and these generate all regular functions
  over `F` (`adjoin_range_genericCoordinate_eq_top`).
- `pointHomeomorph` packages `pointEquiv` as a homeomorphism `U(F) ≃ₜ Fⁿ`.
- `subgroupCoordinates M χ hy : Fⁿ ≃ₜ subgroupFunctorPoints (Dynamic.unipotent λ)` composes
  its inverse with the homeomorphism from `U(F)` onto the points of the unipotent subgroup
  functor in `G(F)` with the subspace topology (`rationalPointSubgroupHomeomorph`, for the
  closed subgroup `Dynamic.Affine.unipotentHom λ`). By `subgroupCoordinates_apply_coe`, the
  point with coordinates `v` is `rationalPoints.map (unipotentHom λ) (pointEquiv.symm v)`.
- `subgroupCoordinates_preimage_integralPoints`: the points with coordinates `v` that lie in
  `M.integralPoints` are exactly those with all `v j ∈ 𝒪`. The integral points of `U_M(χ)`
  are those whose image in `G(F)` is integral for `M`, because the model inclusion
  `DynamicUnipotent.inclusion` is a closed subgroup (`Hom.mem_integralPoints_of_map_mem`
  and `Hom.map_mem_integralPoints`), and `mem_integralPoints_iff` applies.
- `genericModelPointMulEquiv`, `modelPointMulEquiv` and `subgroupMulEquiv` identify, as
  groups, `U(F)`, the `F`-points of the model group, the `F`-points of the corepresented
  dynamic unipotent functor of the model, and the points of the subgroup functor in `G(F)`
  (the Library `IntegralModel.modelPointEquiv` and `affinePointsEquiv`).
- `pointEquiv_apply_eq_coord` and `subgroupCoordinates_symm_apply`: the coordinates of a
  point are the values `coord e h (y j)` of `y` at the corresponding point `h` of the
  corepresented dynamic unipotent functor.

## Lie algebra coordinates

- `isAffineHom_unipotentGroup`: the corepresented dynamic unipotent group of the model is
  affine over `𝒪`.
- `modelLieCoordEquiv M χ hy A`, for an `𝒪`-algebra `A`, is the Lie kernel coordinate
  isomorphism `Corepresented.lieKernelCoordEquiv` of `U_M(χ)` over `A`: the Lie algebra of
  `U_M(χ)` over `A` is `Aⁿ` through the infinitesimal parts of `y`.
  `modelLieCoordEquiv_map` states that change of coefficients `𝒪 → F` acts coordinatewise.
- `genericLieCoordEquiv M χ hy : Fⁿ ≃ₗ[F] GenericLie 𝒪 U` composes the inverse of the
  coordinates over `F` with the generic Lie identification of the model
  (`IntegralModel.genericLieEquiv`).
- `genericLieCoordEquiv_mem_lieLattice_iff`: a vector lies in the Lie lattice of `U_M(χ)`
  (`IntegralModel.lieLattice`, the image of the Lie algebra over `𝒪`) exactly when all its
  coordinates lie in `𝒪`. Indeed the Lie map of the model is change of coefficients
  followed by `genericLieEquiv`, and change of coefficients acts coordinatewise.
- Assuming `U` affine over `F` (`IsAffineHom`), `lieSpaceEquiv M χ hy` is
  `genericLieCoordEquiv` followed by `GenericLie.equiv`, with values in
  `Additive (lieKernel U F)`, and `lieSpaceEquiv_mem_lieLattice_iff` restates the lattice
  criterion.
- `targetMapLinear_unipotentHom_injective`: the differential of the closed immersion
  `unipotentHom λ : U ⟶ G` is injective (`Lie.targetMapLinear_injective`).
- `unipotentLieEquiv M χ hy : Fⁿ ≃ₗ[F] range (Lie.targetMapLinear (unipotentHom λ) F)` is
  `lieSpaceEquiv` followed by the differential onto its image, with
  `unipotentLieEquiv_apply_coe`.
- `unipotentLieEquiv_mem_lieLattice_iff`: a vector of `𝔲 = Lie(U) ⊆ Lie(G)` with
  coordinates `v` lies in the Lie lattice `M.lieLattice` of `M` exactly when all `v j ∈ 𝒪`.
  The Lie lattice of a closed model subgroup is the intersection of the ambient lattice
  with its generic Lie algebra (`Hom.map_lieLattice_eq_inf`, for the closed immersion
  `DynamicUnipotent.inclusion`), and the differential is injective.

So the polynomial coordinates `y` give at once coordinates on `U(F)` in which `U(F) ∩ M(𝒪)`
is `𝒪ⁿ`, and linear coordinates on `𝔲` in which `𝔲 ∩ Lie(M)` is `𝒪ⁿ`.

## Provenance

These are internal constructions of the Library, used for the change of variables from
the unipotent radical to its Lie algebra in the weighted fundamental lemma (Waldspurger
2009, §4.4). The Lean statements are not quoted from a published source.
