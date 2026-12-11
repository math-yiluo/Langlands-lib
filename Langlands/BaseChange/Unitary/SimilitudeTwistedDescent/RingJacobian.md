# Haar measure on the parabolic radical over a commutative ring

Let `C` be a similitude model over a commutative multiplier ring `S` with matrix algebra `R`,
`P` a standard Levi shape, and `k` a field acting on `R` through `S`, with `R` finite
dimensional over `k`. The module `RingLayers` gives the skew-adjoint layers
`C.ringSkewLayerScalars P k r` as `k`-subspaces, with bases `C.ringLayerBasis P k r` and
layer coordinates `C.ringLayerCoord P k r`. This module computes Haar measures on the
parabolic radical layer by layer in these coordinates. It repeats the parts of
`Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.RadicalJacobian` that do not involve
the discriminant, over an arbitrary commutative multiplier ring, and adds a statement for
displacements of automorphisms. In the unramified case `S` is the cyclic étale algebra `L` and
`k = F` [Labesse, Astérisque 257 (1999), pp. 90–91].

## Linear maps of a layer in coordinates

- `ringLayerMatrixMap P k r T` is a `k`-linear endomorphism `T` of the `r`-th layer written in
  the coordinates of its basis; `det_ringLayerMatrixMap` says it has the determinant of `T`
  (`LinearMap.det_conj`).
- `ringLayerMatrixEquiv P k r T hT` is the same map as a linear equivalence when
  `det T ≠ 0` (`LinearMap.equivOfIsUnitDet`). `ringLayerMatrixEquiv_apply` and
  `det_ringLayerMatrixEquiv` give its values and its determinant.
- `ringLayerCoord_eq_of_layerVector`: if `Φ : R →ₗ[k] R` preserves the `r`-th layer and the
  layer vector of `h` is `Φ` applied to that of `g`, then the layer coordinates of `h` are
  those of `g` transformed by the restriction of `Φ`. The proof unfolds `ringLayerCoord`.

## The adjoint action of the Levi

- `ringConjLinear_mem_ringSkewLayer`: conjugation by the matrix of a standard Levi element
  preserves each skew-adjoint layer. The block support is kept by the block-diagonal matrices
  of the Levi (`ringConjLinear_mem_ringBlockSupport`), and skewness by `adjoint_ringConjLinear`.
- `ringLayerConj P k x r` is this conjugation on the `r`-th layer as a `k`-linear map.
  `ringLayerConj_apply`, `ringLayerConj_mul` and `ringLayerConj_one` say that it is an action.
  Hence `det_ringLayerConj_inv_mul_det` (`det Ad(x⁻¹) · det Ad(x) = 1`) and
  `det_ringLayerConj_ne_zero`.
- `ringLayerCoord_normalizerConj`: the layer coordinates of `x g x⁻¹` are those of `g`
  transformed by `ringLayerConj P k x r`. This follows from `ringLayerCoord_eq_of_layerVector`
  and `ringLayerVector_conj`.

## The modulus

- `ring_parabolicModulus_eq_closedNormalizerCharacter`: the parabolic modulus of a standard
  Levi element is the Haar character `HaarModulus.closedNormalizerCharacter` of its
  conjugation on the closed parabolic radical. The proof unfolds `parabolicModulus_eq` and
  `closedNormalizerCharacter_eq` and compares the Haar characters for the two Borel
  structures (`mulEquivHaarChar_congr_borel`).
- `ringLayerModulus P k x = ∏_{r < n} |det_k (ringLayerConj P k x r)|`, the absolute value
  being `residueAbsoluteNNReal k`, the normalized absolute value of the local field `k`.
- `ring_parabolicModulus_eq_layerModulus y hy hk x`: for a nonarchimedean local field `k`
  with `algebraMap k S` continuous, `2` invertible in `S`, and a unit `y` of `S` whose powers
  `C.scalar (y ^ j)` tend to `0`, the parabolic modulus of `x` is `ringLayerModulus P k x`.
  The proof applies `HaarModulus.VectorFiltration.vectorFiltrationHaarModulus` to the
  filtration `ringRadicalFiltration`. Its hypotheses come from `RingFiltration` and
  `RingLayers`: compact open subgroups exist (`ring_exists_isCompact_openSubgroup`, using
  `y`), and the coordinates are continuous, open and surjective homomorphisms. On the `r`-th
  layer the coordinate map is `ringLayerMatrixEquiv` of `ringLayerConj P k x r`
  (`ringLayerCoord_normalizerConj`). The factor of each layer is
  `distribHaarChar k (det ·)`, which equals `|det|` (`distribHaarChar_eq_residueAbsoluteNNReal`).

## Displacements of automorphisms

`ring_map_twistedConjugationMap_of_layers y hy hk α hα Φ hΦ hαΦ hT μ` concerns a continuous
automorphism `α` of the similitude group and a `k`-linear map `Φ : R → R` with these
properties:

- `α g` lies in the `r`-th step of `ringRadicalFiltration` if and only if `g` does, for
  `r ≤ n` (`hα`);
- `Φ` preserves every skew-adjoint layer (`hΦ`);
- for `g` in the `r`-th step, `r < n`, the layer vector of `α g` is `Φ` applied to that of
  `g` (`hαΦ`);
- `1 - Φ` is invertible on every layer (`hT`).

Then for a Haar measure `μ` on the first step `ringRadicalFiltration P 0`, the image of `μ`
under the displacement `u ↦ (α u)⁻¹ u`
(`QuotientIntegration.twistedConjugationMap` of the automorphism `α` restricted to the first
step) is `(∏_{r < n} |det_k(1 - Φ)|)⁻¹ • μ`, where `1 - Φ` is restricted to the `r`-th layer.

The proof applies
`HaarModulus.VectorFiltration.map_twistedConjugationMap_of_automorphismFiltration` from the
module `AutomorphismFiltration`. On the `r`-th layer its linear map is `ringLayerMatrixEquiv`
of `1 - Φ`. The layer coordinates of `u` minus those of `α u` are the coordinates of
`(1 - Φ)` applied to the layer vector of `u`, by `ringLayerCoord_eq_of_layerVector` and
`hαΦ`. The resulting factor `displacementFiltrationFactor` is the product of the inverses of
`distribHaarChar k (det (1 - Φ))`, which is rewritten as `|det_k(1 - Φ)|⁻¹` as above.
