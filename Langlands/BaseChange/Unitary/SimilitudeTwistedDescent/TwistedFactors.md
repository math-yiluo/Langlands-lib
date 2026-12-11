# The twisted Jacobian and the modulus of a norm

Let `D` be an unramified similitude datum over a characteristic-zero nonarchimedean local field
`F`, with cyclic étale algebra `L`, generator `σ` of order `d` and generator `θ` acting entrywise
on the upper matrix algebra `R_L` (`D.matrixAction`). Let `P` be a standard Levi shape of the base
model and `PL = D.upperLeviShape P` its scalar extension.

The descent of twisted orbital integrals to a standard Levi (Labesse, Astérisque 257 (1999),
pp. 90–91) compares two factors over `L`, attached to a Levi element `x`, with the
corresponding factors over `F` of a norm `γ` of `x`: the modulus of the parabolic subgroup and
the Jacobian of the map `u ↦ u⁻¹ x θ(u)` on the unipotent radical. This module proves these two
identities, layer by layer, in the form that the modules
`Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.RadicalJacobian` (over `F`) and
`Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.RingJacobian` (over `L`, with
determinants over `F`) use.

## Restriction of scalars

- `isCompl_restrictScalars`: if `p` and `q` are complementary `S`-submodules of an `S`-module
  `V` and `k → S` is a scalar tower, the `k`-submodules `p.restrictScalars k` and
  `q.restrictScalars k` are complementary.

## Squares of layer products over a commutative ring

For a similitude model `C` over a commutative ring `S` in which `2` is invertible, a standard Levi
shape `P`, a unit `e` of the coefficient ring with `ē = -e`, and a field `k` over which `R` is
finite-dimensional through `S`, let `π = ringUpperProj P` be the projection onto the strictly
upper blocks. Let `f` be a `k`-linear endomorphism of `R` that commutes with left multiplication
by the scalar matrix of `e`, and that preserves the strictly upper blocks of every depth
(`ringUpperBlocks P r`), every layer (`ringLayerBlocks P r`) and every skew-adjoint layer
(`ringSkewLayer P r`), all viewed over `k`.

- `ringUpperProj_restrictScalars_of_mem`, `ringUpperProj_restrictScalars_of_mem_compl`: `π`,
  viewed over `k`, fixes the strictly upper blocks and kills the complementary blocks.
- `det_comp_ringUpperProj_add_eq_prod_sq`:
  `det_k(f ∘ π + (1 - π)) = (∏_{r < n} det_k(f on the r-th skew-adjoint layer))²`.
- `det_id_sub_comp_ringUpperProj_eq_prod_sq`:
  `det_k(1 - f ∘ π) = (∏_{r < n} det_k(1 - f on the r-th skew-adjoint layer))²`.

Proof. The first factor `det_comp_proj_add_eq` (respectively `det_id_sub_comp_proj_eq`) of
`Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.RingUpperProjection` reduces the
determinant to that of `f` (respectively `1 - f`) on the strictly upper blocks, using the
complement given by `isCompl_ringUpperBlocks` and `isCompl_restrictScalars`.
`det_restrict_ringUpperBlocks` of
`Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.RingLayerSplitting` splits this into the
product of the determinants on the layers, and `det_restrict_ringLayerBlocks` there writes each
layer determinant as the square of the determinant on the skew-adjoint layer. For `1 - f`, the
hypotheses are passed from `f` to `1 - f`: submodules are closed under differences, and `1 - f`
commutes with multiplication by the scalar matrix of `e` because `f` does.

## Squares of layer products over the base field

For a similitude model `C` over a characteristic-zero field `F`, with `R` finite-dimensional over
`F`:

- `isCompl_upperBlocks_ringNonUpperBlocks`: the strictly upper blocks and the complementary
  blocks are complementary subspaces.
- `det_comp_upperProj_add_eq_prod_sq`, `det_id_sub_comp_upperProj_eq_prod_sq`: the same two
  identities over `F`, for an `F`-linear `f` that satisfies the hypotheses above with the
  field-level supports `upperBlocks`, `layerBlocks` and `skewLayer`. The proofs follow the ring
  versions, with `det_restrict_upperBlocks` and `det_restrict_layerBlocks` of
  `Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.LayerSplitting`.
- `conjLinear_coeffMatrix_mul`: conjugation by a unit commutes with left multiplication by a
  scalar matrix, since scalar matrices are central for the matrix multiplication
  (`coeffMatrix_commute`).

When `F` is in addition a nonarchimedean local field and the coefficient conjugation is
nontrivial (so that `exists_skew_unit` provides a skew-adjoint unit `e`), for a standard Levi
element `γ`:

- `layerModulus_sq`: `layerModulus P γ² = |det_F(Ad(γ) ∘ π + (1 - π))|`, where the right side is
  the determinant of `ringUpperConjExtend P γ`.
- `radicalJacobian_sq`: `radicalJacobian P γ² = |det_F(1 - Ad(γ⁻¹) ∘ π)|`.

Here `|·|` is the normalized absolute value `residueAbsoluteNNReal F`. Both follow from the
identities above applied to `f = Ad(γ)` and `f = Ad(γ⁻¹)`, which preserve every block support
(`conjLinear_mem_blockSupport`) and every skew-adjoint layer (`conjLinear_mem_skewLayer`). The
absolute value is multiplicative, so the square of the product of the layer absolute values is
the absolute value of the square of the product of the layer determinants.

## The twisted layer map

For the datum `D`:

- `matrixAction_adjoint`, `matrixAction_symm_adjoint`: `θ` and `θ⁻¹` commute with the adjoint
  involution of the upper model, since the coefficient action commutes with the coefficient
  conjugation (`coefficientAction_conj`).
- `matrixAction_ringCoeffMatrix`, `matrixAction_symm_ringCoeffMatrix_extend`: `θ` maps scalar
  matrices to scalar matrices, and `θ⁻¹` fixes the scalar matrices of coefficients extended from
  the base model.
- `extendSkewUnit e`: the unit of the upper coefficient ring obtained by extending a unit `e` of
  the base coefficient ring. By `extendSkewUnit_conj`, it is skew (its conjugate is its
  negative) when `e` is.
- `twistedLayerMap y = Ad(y⁻¹) ∘ θ⁻¹`, an `F`-linear endomorphism of `R_L`
  (`twistedLayerMap_apply`). It is the linear map of the twisted conjugation on the unipotent
  radical (`ring_map_twistedConjugationMap_of_layers` in
  `Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.RingJacobian`).
- `twistedLayerMap_mem_ringBlockSupport`: for `y` in `ringDiagUnits PL`, the map preserves every
  block support of the form `T(blockOf i, blockOf j)`. Here `θ⁻¹` preserves supports
  (`matrixAction_symm_mem_ringSupportSubmodule`), and conjugation by the block-diagonal unit
  `y⁻¹` preserves block supports.
- `twistedLayerMap_mem_ringSkewLayer`: for `y` the matrix of a standard Levi element, the map
  preserves every skew-adjoint layer, since `θ⁻¹` commutes with the adjoint.
- `twistedLayerMap_ringCoeffMatrix_mul`, `ringConjLinear_ringCoeffMatrix_mul`: the twisted layer
  map commutes with left multiplication by scalar matrices of coefficients extended from the
  base, and conjugation commutes with left multiplication by every scalar matrix.
- `invertibleTwoExtension`: `2` is invertible in `L`, as the image of `2⁻¹ ∈ F`.

## The modulus and the twisted Jacobian of a norm

Let `x` be an element of the upper standard Levi for `PL`, `γ` an element of the base standard
Levi for `P`, and `c ∈ ringDiagUnits PL` with
`orderedNorm D.ambientAction D.degree x = c⁻¹ · bc(γ) · c`, where `bc = D.ambientExtend` is the
base change and `x`, `γ` stand for their matrices. Suppose the coefficient conjugation of the
base model is nontrivial.

- `ringLayerModulus_eq_layerModulus`: `ringLayerModulus PL F x = layerModulus P γ`. The left side
  is the product over the layers of `|det_F Ad(x)|` on the skew-adjoint layers of `R_L` viewed
  over `F`.
- `prod_det_id_sub_twistedLayerMap_eq`: for `Φ = twistedLayerMap x`, which preserves the
  skew-adjoint layers over `F` (hypothesis `hΦ`),
  `∏_{r < n} |det_F(1 - Φ on the r-th skew-adjoint layer)| = radicalJacobian P γ`.

Proof. Both sides are nonnegative reals, so it suffices to compare their squares (and, for the
modulus, `d`-th powers of the squares). For the modulus, the ring identity
`det_comp_ringUpperProj_add_eq_prod_sq`, with `k = F`, `S = L`, `f = Ad(x)` and the skew unit
`extendSkewUnit e₀`, writes the square of the left side as
`|det_F((ringUpperConjExtend PL x) over F)|`. `layerModulus_sq` writes the square of the right
side as `|det_F(ringUpperConjExtend P γ)|`. The `d`-th powers of these two determinants agree by
`det_ringUpperConjExtend_pow_eq` of
`Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.TwistedDeterminants`. Taking `d`-th roots
and then square roots (`pow_left_inj₀`) gives the identity. For the Jacobian,
`det_id_sub_comp_ringUpperProj_eq_prod_sq` with `f = Φ` writes the square of the left side as
`|det_F(1 - Φ ∘ π_L)|`, and `radicalJacobian_sq` writes the square of the right side as
`|det_F(1 - Ad(γ⁻¹) ∘ π_F)|`. These two determinants are equal by `det_id_sub_twistedUpper_eq`
of the same module.
