# Splitting the layers of the strictly upper blocks over a commutative ring

Let `C` be a similitude model over a commutative multiplier ring `S`, `M = ∏_w B_w` its
coefficient algebra with conjugation `m ↦ m̄` (`C.unitary.coefficientConjugation`), and `P` a
standard Levi shape. This module repeats
`Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.LayerSplitting` over an arbitrary
commutative multiplier ring, using the ring-valued supports of the module `RingSupports`;
declarations carry the prefix `ring`. Three things change:

- `2` is assumed invertible in `S` (`[Invertible (2 : S)]`), and `⅟2` replaces `2⁻¹`;
- determinants are taken over a field `k` acting on `R` through `S`
  (`[Algebra k S] [Module k R] [IsScalarTower k S R]`), on the `k`-subspaces obtained from the
  `S`-submodules by `Submodule.restrictScalars`;
- the unit `e` with `ē = -e` is a hypothesis. The field version constructs one
  (`exists_skew_unit`), using that a nonzero scalar is invertible. In the unramified case
  `S` is the cyclic étale algebra `L`, which is not a field, and `e` is the image of a unit of
  the coefficient algebra of the base model.

## Central coefficient matrices

- `ringCoeffMatrix : M →+* R` sends `m` to the scalar matrix with entry `m_w` in each factor
  (`ringCoeffMatrix_component`). These matrices multiply entrywise
  (`ringCoeffMatrix_mul_entry`, `mul_ringCoeffMatrix_entry`), are central
  (`ringCoeffMatrix_commute`), preserve every support submodule
  (`ringCoeffMatrix_mul_mem_ringSupportSubmodule`), and satisfy
  `ringCoeffMatrix(m)* = ringCoeffMatrix(m̄)` (`adjoint_ringCoeffMatrix`, from
  `adjoint_entry`).
- `ringUpperBlocks_eq_bot_of_le`: there are no blocks at distance more than `n`.

## The layers

Assume `2` is invertible in `S` and `e` is a unit of `M` with `ē = -e`. Write
`V_r = ringSkewLayer P r` and `W_r = ringLayerBlocks P r`.

- `ringLayerBlocks_eq_ringSkewLayer_sup`: `W_r = V_r + e V_r` as `S`-submodules. A matrix
  `Y ∈ W_r` is `½(Y - Y*) + e · (e⁻¹ · ½(Y + Y*))`. The first summand is skew-adjoint, and so
  is the second factor, because `e⁻¹` is central with `(e⁻¹)* = -e⁻¹`. Both lie in `W_r`
  because the adjoint involution preserves `W_r` (`adjoint_mem_ringLayerBlocks`).
- `disjoint_ringSkewLayer_map`: `V_r ∩ e V_r = 0`. If `Y = e Z` with `Y` and `Z`
  skew-adjoint, then `Y* = Z* ē = (-Z)(-e) = Y`, so `2Y = 0` and `Y = 0` since `2` is
  invertible.
- `ringLayerBlocks_restrictScalars_eq_sup`: the same splitting for the underlying
  `k`-subspaces, with multiplication by `e` seen as a `k`-linear map; it follows from
  `Submodule.restrictScalars_sup`.
- `det_restrict_ringLayerBlocks`: if `R` is finite-dimensional over `k` and the `k`-linear
  map `f` commutes with multiplication by `e` and preserves `V_r` and `W_r`, then
  `det_k(f | W_r) = det_k(f | V_r)²`. The proof applies `det_restrict_sup_map` of the module
  `Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.DeterminantSplitting`. Multiplication
  by the unit `e` is injective, and disjointness over `k` follows from disjointness over `S`
  (`Submodule.disjoint_restrictScalars_iff`).

## All strictly upper blocks

`det_restrict_ringUpperBlocks`: if the `k`-linear map `f` preserves every
`ringUpperBlocks P r` and every `W_r`, then
`det_k(f | ringUpperBlocks P r) = ∏_{r ≤ j < n} det_k(f | W_j)`. The proof is by induction on
`n - r`. It uses the splitting `ringUpperBlocks P r = W_r ⊕ ringUpperBlocks P (r + 1)`
(`ringUpperBlocks_eq_layer_sup`, `disjoint_ringLayerBlocks_ringUpperBlocks`) over `k`, and
`det_restrict_sup`. When `r ≥ n` the subspace is zero (`ringUpperBlocks_eq_bot_of_le`) and the
determinant is `1`.
