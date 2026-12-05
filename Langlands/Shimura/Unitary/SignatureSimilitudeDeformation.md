# Diagonal deformations in normalized similitude frames

Module `Langlands.Shimura.Unitary.SignatureSimilitudeDeformation`.

Matrix lemmas used to deform a semisimple similitude into regular ones inside a
normalized eigenframe (module `Langlands.Shimura.Unitary.SignatureSimilitudeFrame`), and
to control conjugates of the deformations uniformly. All statements are about complex
`n × n` matrices; the proofs are elementary and self-contained.

## Commutants

- `mul_diagonal_eq_diagonal_mul_iff`: `X diag(d) = diag(d) X` if and only if `X i j = 0`
  whenever `d i ≠ d j` (compare entries: `X i j d j = d i X i j`).
- `conj_units_inj`, `commute_conj_diagonal_iff`: `X` commutes with `U diag(d) U⁻¹` exactly
  when `U⁻¹ X U` has no entry joining different values of `d`.
- `commute_conj_diagonal_of_commute`: if `w` is constant on the level sets of `d`, every
  matrix commuting with `U diag(d) U⁻¹` commutes with `U diag(w) U⁻¹`.

## Spectrum of a framed matrix

If `A U = U diag(d)` with `U` invertible:

- `charpoly_eq_prod_of_frame`: the characteristic polynomial of `A` is `∏ᵢ (X - d i)`
  (from `Matrix.C_det_mul_charpoly_of_mul_eq_mul` and `Matrix.charpoly_diagonal`);
- `charpoly_roots_of_frame`, `mem_charpoly_roots_of_frame`: its roots are the multiset of
  the `d i` (`Polynomial.roots_multiset_prod_X_sub_C`);
- `charpoly_roots_nodup_of_frame`: the roots are distinct when `d` is injective.

## Rotations

`frameAngle c d i` is `i + 1` when `|d i|² = c` (a self-paired index) and `0` otherwise;
`frameRotation c d s i = exp(i s · frameAngle c d i)`.

- `frameRotation_zero`, `frameRotation_of_not_selfPaired`, `normSq_frameRotation`,
  `continuous_frameRotation`: the rotation is `1` at `s = 0` and at the indices that are
  not self-paired, has modulus one, and is continuous in `s`.
- `similitudeFrameGram_rotation`: `conj(w i) w j = 1` wherever the normal form
  `similitudeFrameGram c d` has a nonzero entry, for `w = frameRotation c d s`; with
  `diagonal_conjTranspose_mul_mul_diagonal` this says that `diag(w)` preserves the normal
  form.
- `eventually_injective_rotation`: if `c ≠ 0` and equal eigenvalues `d i = d j` (`i ≠ j`)
  occur only at self-paired indices, then for all sufficiently small `s > 0` the rotated
  eigenvalues `d k · frameRotation c d s k` are pairwise distinct. Two different values of
  `d` stay apart by continuity; two equal self-paired values `d i = d j` are separated
  because `exp(i s (i - j)) ≠ 1` for `0 < s < π / (n + 1)`.
- `normSq_eq_of_eq_of_ne`: for an eigenframe of a similitude of a form with at most one
  negative square, equal eigenvalues at two different indices are self-paired (from
  `exists_hyperbolic_partner`: the two indices that are not self-paired have different
  eigenvalues `z` and `c / conj(z)`).

## The split torus

`splitDiagonal i₀ i₁ r` is `r` at `i₀`, `conj(r)⁻¹` at `i₁` and `1` elsewhere.
`similitudeFrameGram_splitDiagonal`: when `i₀ ≠ i₁` are exactly the indices that are not
self-paired and `r ≠ 0`, it preserves the normal form.

## A Lagrange formula with norm bounds

`linearProduct X l` is the ordered product `∏_{μ ∈ l} (X - μ)` and
`indexProduct X s v = ∏_{k ∈ s} (X - v k)` (over `s.toList`).

- `linearProduct_conj`, `linearProduct_diagonal`, `indexProduct_conj`,
  `indexProduct_diagonal`: the products commute with conjugation and are computed
  entrywise on diagonal matrices.
- `diagonal_eq_lagrange`: if `w k = 1` for `k ∉ {i₀, i₁}` (`i₀ ≠ i₁`) and
  `D₀ = ∏_{k ≠ i₀} (v i₀ - v k)`, `D₁ = ∏_{k ≠ i₁} (v i₁ - v k)` are nonzero, then
  `diag(w) = 1 + ((w i₀ - 1)/D₀) ∏_{k ≠ i₀} (diag(v) - v k) + ((w i₁ - 1)/D₁) ∏_{k ≠ i₁} (diag(v) - v k)`.
  Only the two denominators `D₀`, `D₁` occur; the other eigenvalues of `v` may come close
  to each other.
- With the `L^∞` operator norm (`open scoped Matrix.Norms.Operator`):
  `norm_one_matrix_le`, `norm_linearProduct_le` (`‖∏ (X - μ)‖ ≤ ∏ (‖X‖ + ‖μ‖)`),
  `norm_indexProduct_le`, and `norm_conj_le_of_lagrange`: for `t = U diag(v) U⁻¹`,
  `y = U diag(w) U⁻¹` as above and any invertible `V`, the norm of `V⁻¹ y V` is at most
  `1 + |(w i₀ - 1)/D₀| ∏_{k ≠ i₀} (‖V⁻¹ t V‖ + |v k|) + |(w i₁ - 1)/D₁| ∏_{k ≠ i₁} (‖V⁻¹ t V‖ + |v k|)`.
  This bounds the conjugates of `y` by those of `t`, uniformly as long as `D₀`, `D₁` stay
  away from zero.
