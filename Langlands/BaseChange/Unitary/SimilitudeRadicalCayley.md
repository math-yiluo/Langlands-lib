# Cayley coordinates on the standard radicals of unitary similitude groups

The module `Langlands.BaseChange.Unitary.SimilitudeRadicalCayley` relates the standard
radical `C.standardRadical P` of a similitude model `C : SimilitudeModel S n` to its Lie
algebra, for a standard Levi shape `P`. It supplies the hypotheses of
`mulEquivHaarChar_eq_addEquivAddHaarChar_of_triangular` (module
`Langlands.HarmonicAnalysis.GradedTriangularModulus`) for conjugation by a diagonal
similitude. The modulus itself is computed in
`Langlands.BaseChange.Unitary.SimilitudeRadicalModulus`.

Notation: `R = C.unitary.R = ∀ w, Matrix (Fin n) (Fin n) (B w)` is the matrix product
algebra and `x ↦ x*` its involution `C.unitary.involution`. `cb_w` is the block label
`(P.blocks w).coordinateBlock` of a coordinate.

## Block shapes

In namespace `Langlands.GeneralLinear.BlockShape`, `blockOffset r` is the first coordinate
`∑_{l < r} size l` of the block with label `r`. The lemma
`le_coordinateBlock_iff_blockOffset_le` characterizes block labels by offsets. From it,
`coordinateBlock_mono` shows that block labels are monotone in the coordinate. The lemma
`reverse_coordinateBlock_rev` shows that reversing the shape and the coordinates reverses the
labels. `isStrictUpper_iff_coordinateBlock` describes strict upper block triangularity
through labels.

## The block height filtration

- `involution_apply_entry`: `x* (w, i, j) = c_w (x (w̄, rev j, rev i))`, from the
  antidiagonal standard form.
- `addRadicalFiltration P k`: the additive subgroup of `x ∈ R` with `x (w, i, j) = 0`
  whenever `cb_w j < cb_w i + k`, that is, whenever the column block lies fewer than `k` steps
  to the right of the row block. `isNilpotentFiltration_radicalFiltration` shows that it is an
  `IsNilpotentFiltration` vanishing at `n`. Also `⅟2 ∈ F 0`
  (`invOf_two_mem_radicalFiltration`).
- `involution_mem_radicalFiltration`: the involution preserves every `F k`. This holds
  because the shape at `w̄` is the reverse of the shape at `w`, a field of
  `StandardLeviShape`.
- `mem_standardRadical_iff`: `g ∈ C.standardRadical P` exactly when `g - 1 ∈ F 1`.

## Multiplier and unitarity

`multiplier_eq_one_of_mem_standardRadical`: an element `g` of the standard radical has
multiplier one. Indeed `g g* = ν(g)` is a scalar, while `g - 1` and `g* - 1` lie in `F 1`,
so the diagonal entries of `g g*` are `1`. Hence `g g* = 1`
(`matrixUnit_mul_involution_of_mem_standardRadical`).

## The Cayley transform

- `antiRadical P`: the skew-adjoint elements `{x ∈ F 1 | x* = -x}`, the Lie algebra of
  the radical.
- `cayleyInv_mem_antiRadical`: for `g` in the radical, `nilCayleyInv n g ∈ antiRadical P`.
  This is `mul_antiMap_eq_one_iff` of `Langlands.Algebra.FilteredCayleyTransform` applied
  to the anti-involution, with `g g* = 1`.
- `antiRadicalCayleyUnit`, `cayleyElement`: conversely, `nilCayley n x` is a unit and a similitude of
  multiplier one, and it lies in the radical (`cayleyElement_mem_standardRadical`).
- `radicalCayleyEquiv P` and `radicalCayleyHomeomorph P` (for `[NeZero n]`): the inverse
  Cayley transform `C.standardRadical P ≃ₜ C.antiRadical P`. Both directions are
  polynomial, hence continuous (`continuous_nilCayley`, `continuous_nilCayleyInv`).

## The height grading and triangularity

- `heightMask P k` keeps the entries whose column block lies exactly `k` steps to the
  right of the row block. On `F 1` the masks of heights `1, …, n` sum to the identity
  (`sum_heightMask`), and they commute with the involution
  (`involution_heightMask`).
- `heightPiece P k`: the skew-adjoint elements of height exactly `k`.
- `heightGrading P : C.antiRadical P ≃ₜ+ ∀ k : Fin n, C.heightPiece P (k + 1)`: the
  decomposition by height.
- `heightGrading_triangular`: let `g` be in the radical and `v` skew-adjoint. Under the
  Cayley coordinates of `v ↦ g · v`, the change of the height `i + 1` component depends only
  on the components of smaller height. This is `cayleyInv_mul_sub_mem` of
  `FilteredCayleyTransform` together with the masks.

## Conjugation by diagonal similitudes

- `unitConj a : R →+* R` is `x ↦ a x a⁻¹`. By `involution_unitConj`, conjugation by a
  similitude commutes with the involution. This holds because `g* = ν(g) g⁻¹` with `ν(g)`
  central.
- For `t ∈ C.T` (diagonal), `unitConj_apply_of_mem_T` gives the entries
  `t_{w,i} x (w, i, j) (t⁻¹)_{w,j}`. Hence conjugation preserves each `F k` and the
  skew-adjoint radical, and `antiRadicalConj P ht` is the resulting topological additive
  automorphism of `antiRadical P`.
- `radicalCayley_normalizerConj`: the inverse Cayley transform carries
  `HaarModulus.normalizerConj (C.standardRadical P) ⟨t, hN⟩` to `antiRadicalConj P ht`,
  because ring automorphisms commute with `nilCayleyInv` (`map_nilCayleyInv`).

## Provenance

This is the standard identification of a unipotent radical with its Lie algebra, used to
compute the modulus `δ_P`. The Lean proof uses the Cayley transform in place of the
exponential. On nilpotent elements it is a polynomial needing only that `2` be invertible.
It carries skew-adjoint elements to unitary ones by a purely ring-theoretic argument,
`mul_antiMap_eq_one_iff`. The unramified unitary groups are those of Labesse,
*Fonctions élémentaires et lemme fondamental pour le changement de base stable*, Duke Math.
J. 61 (1990), §3.
