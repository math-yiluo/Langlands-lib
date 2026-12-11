# Layers of the parabolic radical

Let `C` be a similitude model over a field `F` with matrix algebra `R`, and `P` a standard Levi
shape. The module `RadicalFiltration` filters the parabolic radical by the subgroups
`C.radicalFiltration P r` of similitudes `g` with `g - 1 ∈ upperBlocks P r`. It attaches to
such a `g` its layer vector `C.layerVector P r g`, the part of `g - 1` at block distance
exactly `r + 1`, which lies in the skew-adjoint layer `C.skewLayer P r`.

This module proves the remaining facts that the general filtration theorems need. In
characteristic zero every skew-adjoint layer matrix is the layer vector of an element of the
filtration step, through the Cayley transform. In a basis of the layer, the layer vector is a
continuous, open, surjective homomorphism onto a coordinate space `F^d`. Every element of the
radical lies in a compact open subgroup. These are the hypotheses of
`HaarModulus.VectorFiltrationHaarModulusStatement` and of
`HaarModulus.VectorFiltration.map_twistedConjugationMap_of_vectorFiltration`. With them the
Haar measure of the radical is computed layer by layer, as in the descent of orbital
integrals to a Levi subgroup [Labesse, Astérisque 257 (1999), pp. 90–91].

## Powers and geometric series

- `pow_succ_mem_upperBlocks`: `X ∈ upperBlocks P r` implies
  `X ^ (m + 1) ∈ upperBlocks P (m (r + 1) + r)`. The proof is induction on `m` with
  `upperBlocks_mul_mem`. Hence `pow_succ_mem_upperBlocks_self` holds, and
  `pow_eq_zero_of_mem_upperBlocks` gives `X ^ (n + 1) = 0`, because block distances are below
  `n`.
- `geomInv X = Σ_{k ≤ n} X ^ k` inverts `1 - X` for such `X` (`mul_geomInv`, `geomInv_mul`).
  `oneSubUnit` is the resulting unit of `R`. `mul_geomInv_mem_upperBlocks` and
  `commute_geomInv` record its support and that it commutes with `X`.
- `adjoint_pow`, `adjoint_geomInv`: the adjoint involution commutes with these polynomial
  expressions.

## The Cayley element

For `Y ∈ upperBlocks P r`, `cayleyUnit` is the unit `(1 + Y/2)(1 - Y/2)⁻¹` of `R`; it uses
that `2` is invertible in `F` (`CharZero F`).

- `cayleyUnit_val_sub_one`: `cayleyUnit - 1 = Y · geomInv (Y/2)`. With `upperBlocks_mul_mem`
  this gives `cayleyUnit_sub_one_mem`: `cayleyUnit - 1 - Y ∈ upperBlocks P (r + 1)`.
- `cayleyUnit_mul_adjoint`: if `Y` is skew-adjoint, then `cayleyUnit · adjoint cayleyUnit = 1`.
  The adjoint of `(1 + Y/2)(1 - Y/2)⁻¹` is `(1 + Y/2)⁻¹ (1 - Y/2)`, and the factors commute.
- `cayley hY`: for `Y ∈ skewLayer P r`, the similitude with matrix component `cayleyUnit` and
  multiplier one. `cayley_mem_radicalFiltration` places it in the `r`-th step, and
  `layerVector_cayley` shows that its layer vector is `Y`.

## Layer coordinates

- `layerDim P r` is the dimension of `skewLayer P r`, and `layerBasis P r` is a fixed basis of
  it.
- `layerCoord P r g` gives the coordinates of the layer vector of `g ∈ radicalFiltration P r`.
  It is additive (`layerCoord_mul`, from `layerVector_mul`). Its kernel is the next step
  (`layerCoord_eq_zero_iff`, from `layerVector_eq_zero_iff`).
- `layerSection P r v` is the Cayley element of the layer matrix with coordinates `v`.
  `layerCoord_layerSection` shows that it is a section of `layerCoord`, so
  `layerCoord_surjective` holds.
- `layerCoord_conj`: for `x` in the standard Levi, the layer coordinates of `x g x⁻¹` are the
  image of those of `g` under `layerConj P x r`, the adjoint action of `x` on the layer.

## Topology

- `exists_isCompact_openSubgroup`: suppose a scalar `y` has powers tending to zero. Then every
  element of `radicalFiltration P 0` lies in a compact open subgroup of it. The proof takes a
  power of the contracting diagonal element `C.contractingDiagonal y` that conjugates the
  element into the hyperspecial level `C.K`
  (`C.eventually_contractingDiagonal_conj_mem_K`). It then pulls back the compact open
  subgroup `levelOfClosedSubgroup C.K (radicalFiltration P 0)` along this conjugation.
- `continuous_scalarMatrix` holds, and `continuousSMul` gives the continuous scalar action of
  `F` on `R`. The latter is a theorem, used through a `let` so that the instance stays local.
- `continuous_layerPart`, `continuous_layerVector`, `continuous_geomInv` and
  `continuous_cayley` assert continuity of the maps involved. For the last, the topology of
  `C.G` is induced from the pair (unit of `R`, multiplier). A unit is continuous in `Y` when
  it and its inverse are; here these are `(1 + Y/2) · geomInv (Y/2)` and
  `(1 - Y/2) · geomInv (-Y/2)`.
- `continuous_layerCoord` and `continuous_layerSection` hold for `F` a nonarchimedean local
  field. Linear maps between finite-dimensional spaces over the complete normed field `F` are
  continuous.
- `isOpenMap_layerCoord`: a continuous homomorphism with a continuous section is open
  (`GroupScheme.Dynamic.GradedCoordinates.isOpenMap_of_continuous_section`).
