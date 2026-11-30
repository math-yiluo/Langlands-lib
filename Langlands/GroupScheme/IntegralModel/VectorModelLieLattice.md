# Lie lattices of retargeted and vector integral models

Lean module: `Langlands.GroupScheme.IntegralModel.VectorModelLieLattice`.

Let `R` be a domain with fraction field `L` (or `K`). This module computes Lie lattices of integral
models (`IntegralModel`, `IntegralModel.lieLattice`) in three situations used to compute the Lie
algebras of root models: models transported along an isomorphism of generic fibres, smooth
models with the same integral points (when homomorphisms of generic fibres preserving integral
points extend to homomorphisms of smooth models), and the matrix vector models `matrixVector R K n B` of the
vector group `𝔾_a^n`. The results are standard (compare Kaletha–Prasad, *Bruhat–Tits Theory: A
New Approach*, 2023, §2.10, Fact 2.10.16, and Remark C.5.5 on vector groups); the formulation and
proofs are internal.

## Retargeting

For an integral model `Q` of `J` and an isomorphism `e : J ≅ H` of generic fibres,
`Q.retarget e` is the same `R`-scheme viewed as a model of `H`.

- `retarget_lieMap`: the Lie map of `Q.retarget e` is the Lie map of `Q` followed by the
  differential `GenericLie.map R e.hom`.
- `lieLattice_retarget`: `(Q.retarget e).lieLattice = Q.lieLattice.map (GenericLie.map R e.hom)`.

Both are unfoldings of the definition of the Lie map through the generic-fibre isomorphism.

## Models with the same integral points

`lieLattice_eq_of_integralPoints_eq hext hM hN h`: if every homomorphism of generic fibres that
preserves integral points extends to a homomorphism of smooth models over `R`
(`HasSmoothHomExtension`), then two smooth models `M`, `N` of `H` with
`M.integralPoints = N.integralPoints` have the same Lie lattice. Proof: the identity of `H`
extends in both directions (`hext` applied to `𝟙 H`), and a homomorphism of models maps the Lie
lattice into the Lie lattice (`Hom.map_lieLattice_le`, with `GenericLie.map_id`).

## Matrix vector models

`vectorGroup_isAffineHom` records that the polynomial vector group over a ring is affine; it is
used as a local instance for the vector groups over `R`, over `K` and for the base change.

- `integralVectorLieCoordinates R n X`: the `ε`-coefficients of the coordinates of an integral
  tangent point `X` of `𝔾_a^n` over `R[ε]`.
- `coordinates_baseChangeIso_affinePoint`, `coordinates_affineMap` and
  `ΓSpecIso_hom_scalarMap_algSpec`: naturality of the standard coordinates of the vector group
  under base change and under change of coefficient algebra.
- `matrixVector_lieMap_val` and `matrixVector_lieMap_coordinates`: the dual-number point
  underlying the generic image of an integral tangent point of `matrixVector R K n B`, and its
  coordinates (the matrix `B` applied to the coordinates over `R`).
- `matrixVector_lieMap_vectorLieCoordinates`: the standard Lie coordinates
  (`RelativeRoot.vectorLieCoordinates` of the natural coordinates of the vector group) of the
  generic image of `X` are `B *ᵥ (algebraMap R K ∘ integralVectorLieCoordinates R n X)`. The
  proof expands the coordinates as sums, uses that the global-sections isomorphism is additive
  and multiplicative, and reads off the `ε`-coefficient.
- `exists_integralVectorLieCoordinates`: every vector `a : Fin n → R` is the `ε`-coefficient
  vector of an integral tangent point (the point with coordinates `ε a`).
- `matrixVector_mem_lieLattice_iff`: a tangent vector `Y` of the vector group over `K` lies in
  the Lie lattice of `matrixVector R K n B` exactly when its standard Lie coordinates are
  `B *ᵥ (algebraMap R K ∘ a)` for some `a : Fin n → R`. Forward direction from the previous
  computation; backward direction from `exists_integralVectorLieCoordinates` and injectivity of
  the Lie coordinates.
