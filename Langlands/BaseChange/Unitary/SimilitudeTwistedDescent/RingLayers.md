# Layers of the parabolic radical over a commutative ring

Let `C` be a similitude model over a commutative multiplier ring `S` with matrix algebra `R`,
and `P` a standard Levi shape. The module `RingFiltration` filters the parabolic radical by
the subgroups `C.ringRadicalFiltration P r` of similitudes `g` with
`g - 1 ∈ ringUpperBlocks P r`. It attaches to such a `g` its layer vector
`C.ringLayerVector P r g`, the part of `g - 1` at block distance exactly `r + 1`, which lies
in the skew-adjoint layer `C.ringSkewLayer P r`.

This module repeats `Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.RadicalLayers`
over an arbitrary commutative multiplier ring; every declaration carries the prefix `ring`.
Two hypotheses replace the base field of that module:

- `2` is invertible in `S` (`[Invertible (2 : S)]`), which the Cayley transform needs;
- coordinates are taken over a field `k` acting on `R` through `S`
  (`[Algebra k S] [Module k R] [IsScalarTower k S R]`), with `R` finite dimensional over
  `k`. The layers are `S`-submodules, and `ringSkewLayerScalars P k r` is the `r`-th layer
  seen as a `k`-subspace (`Submodule.restrictScalars`).

The case of interest is the upper model of an unramified similitude datum over `F`: there
`S` is the cyclic étale algebra `L`, which is not a field, and `k = F`. The layer coordinates
are then continuous, open, surjective homomorphisms onto `F^d`, as the general filtration
theorems for Haar measures require [Labesse, Astérisque 257 (1999), pp. 90–91].

## Powers and geometric series

- `pow_succ_mem_ringUpperBlocks`: `X ∈ ringUpperBlocks P r` implies
  `X ^ (m + 1) ∈ ringUpperBlocks P (m (r + 1) + r)`, by induction on `m` with
  `ringUpperBlocks_mul_mem`. Hence `pow_succ_mem_ringUpperBlocks_self` holds, and
  `pow_eq_zero_of_mem_ringUpperBlocks` gives `X ^ (n + 1) = 0`, because block distances are
  below `n`.
- `ringGeomInv X = Σ_{k ≤ n} X ^ k` inverts `1 - X` for such `X` (`mul_ringGeomInv`,
  `ringGeomInv_mul`). `ringOneSubUnit` is the resulting unit of `R`.
  `mul_ringGeomInv_mem_ringUpperBlocks` and `commute_ringGeomInv` record its support and that
  it commutes with `X`.
- `ring_adjoint_pow`, `adjoint_ringGeomInv`: the adjoint involution commutes with these
  polynomial expressions.

## The Cayley element

For `Y ∈ ringUpperBlocks P r`, `ringCayleyUnit` is the unit `(1 + Y/2)(1 - Y/2)⁻¹` of `R`,
where `Y/2 = ⅟2 • Y`.

- `ringCayleyUnit_val_sub_one`: `ringCayleyUnit - 1 = Y · ringGeomInv (Y/2)`; hence
  `ringCayleyUnit_sub_one_mem`: `ringCayleyUnit - 1 - Y ∈ ringUpperBlocks P (r + 1)`.
- `ringCayleyUnit_mul_adjoint`: if `Y` is skew-adjoint, then
  `ringCayleyUnit · adjoint ringCayleyUnit = 1`. The adjoint of `(1 + Y/2)(1 - Y/2)⁻¹` is
  `(1 + Y/2)⁻¹ (1 - Y/2)`, and the factors commute.
- `ringCayley hY`: for `Y ∈ ringSkewLayer P r`, the similitude with matrix component
  `ringCayleyUnit` and multiplier one. `ringCayley_mem_ringRadicalFiltration` places it in the
  `r`-th step, and `ringLayerVector_ringCayley` shows that its layer vector is `Y`.

## Topology

- `ring_exists_isCompact_openSubgroup`: suppose a unit `y` of `S` has scalar powers tending
  to zero. Then every element of `ringRadicalFiltration P 0` lies in a compact open subgroup
  of it. A power of the contracting diagonal element `C.contractingDiagonal y` conjugates the
  element into the hyperspecial level `C.K`; the compact open subgroup
  `levelOfClosedSubgroup C.K (ringRadicalFiltration P 0)` is pulled back along this
  conjugation.
- `ring_continuous_scalarMatrix`, `continuous_ringLayerPart`, `continuous_ringLayerVector`,
  `continuous_ringGeomInv` and `continuous_ringCayley` assert continuity of the maps
  involved. For the last, the topology of `C.G` is induced from the pair (unit of `R`,
  multiplier); the unit is continuous in `Y` because it and its inverse,
  `(1 + Y/2) · ringGeomInv (Y/2)` and `(1 - Y/2) · ringGeomInv (-Y/2)`, are.

## Layer coordinates over `k`

- `ringLayerDim P k r` is the `k`-dimension of the `r`-th skew-adjoint layer, and
  `ringLayerBasis P k r` is a fixed `k`-basis of it.
- `ringLayerCoord P k r g` gives the `k`-coordinates of the layer vector of
  `g ∈ ringRadicalFiltration P r`. It is additive (`ringLayerCoord_mul`), and its kernel is
  the next step (`ringLayerCoord_eq_zero_iff`).
- `ringLayerSection P k r v` is the Cayley element of the layer matrix with coordinates `v`.
  `ringLayerCoord_ringLayerSection` shows that it is a section of `ringLayerCoord`, so
  `ringLayerCoord_surjective` holds.
- `ringContinuousSMul`: if `algebraMap k S` is continuous, the scalar action of `k` on `R`
  is continuous, since `c • X = scalarMatrix (algebraMap k S c) * X`. It is a theorem, used
  through a `let` so that the instance stays local.
- `continuous_ringLayerCoord` and `continuous_ringLayerSection` hold for `k` a
  nonarchimedean local field with `algebraMap k S` continuous: linear maps between
  finite-dimensional spaces over the complete normed field `k` are continuous.
- `isOpenMap_ringLayerCoord`: a continuous homomorphism with a continuous section is open
  (`GroupScheme.Dynamic.GradedCoordinates.isOpenMap_of_continuous_section`).
