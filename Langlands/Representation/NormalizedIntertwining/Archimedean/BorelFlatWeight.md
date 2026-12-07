# The flat weight of the Borel subgroup

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.BorelFlatWeight`.

Fix a field `F` with `RCLike F` (`ℝ` or `ℂ`) and `N`. For the shape `BlockShape.singletons N`
(all blocks of size one) the standard parabolic is the upper triangular Borel subgroup, its
unipotent radical is the upper unipotent group and its Levi is the diagonal torus. This module
constructs a flat weight for this shape (`FlatWeight` of the module
`Archimedean.PrincipalSeriesFlatSection`), using Gram determinants of the lower rows. Gram
determinants of the lower rows are the classical formula for the diagonal part `a` of the
Iwasawa decomposition `g = u a k` (see the modules `Archimedean.PrincipalSeriesGramFormula` and
`Archimedean.ComplexGramFormula`, whose polarized Gram determinant `ComplexGramFormula.gram` is
used here).

## Definitions

- `BorelFlatWeight.gramDet i x`: for an `N × N` matrix `x` over `F`, the real part of
  `ComplexGramFormula.gram i x (conj x)`, the determinant of `x x^*` on the rows and columns
  `≥ i`, padded by the identity matrix. This is the Gram determinant of the rows
  `i, …, N-1` of `x`. It is real, but the definition takes the real part so that its values lie
  in `ℝ`.
- `BorelFlatWeight.logWeight l g = ([F:ℝ]/2) log (G_l(g) / G_{l+1}(g))` with
  `G_i = gramDet i`.
- `borelFlatWeight : FlatWeight F (BlockShape.singletons N)`, with logarithmic weights
  `logWeight`.

## Main results

- `contDiff_gramDet`: `G_i` is a smooth function on matrices (it is a real polynomial in the
  entries and their conjugates).
- `gramDet_mul`: for `b` upper triangular and `κ κ^* = 1`,
  `G_i(b κ) = ‖∏_{l ≥ i} b_{ll}‖²`.
- `leviEmbedding_val`: the block diagonal matrix of a Levi element `a` of the singleton shape is
  the diagonal matrix of the `1 × 1` entries of `a`.
- `gramDet_iwasawa`: `G_i(u a k) = ∏_{l ≥ i} ‖a_l‖²` for `u` upper unipotent, `a` diagonal,
  `k ∈ K`, written as `GramFormula.diagonalTail i` of the diagonal matrix of the `‖a_l‖²`.
- `gramDet_pos`: `G_i(g) > 0` for every `g ∈ GL_N(F)`.
- `smooth_logWeight`: `L_l` is smooth on `GL_N(F)`.
- `logWeight_iwasawa`: `L_l(u a k) = log |det a_l|_F`. These are the axioms of a flat weight.

## Proof as implemented

- `contDiff_gramDet`: the entries of the padded Gram matrix are constants or sums
  `∑_k x_{pk} conj(x_{qk})`. The determinant is the Leibniz sum of products of entries
  (`Matrix.det_apply'`), and the real part is real-linear.
- `gramDet_mul`: `(b κ)` conjugated is `conj b · conj κ`, `conj b` is upper triangular and
  `κ (conj κ)ᵀ = κ κ^* = 1`. So `ComplexGramFormula.gram_mul` gives
  `d · conj(d)` with `d = GramFormula.diagonalTail i b`, and `d conj(d) = ‖d‖²`
  (`RCLike.mul_conj`).
- `gramDet_iwasawa`: `u a` is upper triangular with diagonal entries `a_l`, since `u` is upper
  unipotent (`BlockShape.singletons_unipotentSubgroup`) and `a` is diagonal
  (`leviEmbedding_val`). Apply `gramDet_mul` and the multiplicativity of the norm.
- `gramDet_pos`: write `g = u a k` (`exists_unipotent_mul_levi_mul_compact` of the module
  `Archimedean.UnipotentLeviCompact`). Each `a_l` is nonzero because it is the determinant of an
  invertible `1 × 1` matrix (`entry_ne_zero`).
- `smooth_logWeight`: at every `g` both Gram determinants are positive, so
  `x ↦ ([F:ℝ]/2) log (G_l(x)/G_{l+1}(x))` is smooth near `g` as a function of matrices. The
  inclusion `GL_N(F) → M_N(F)` is smooth (`Units.contMDiff_val`).
- `logWeight_iwasawa`: by `GramFormula.diagonalTail_succ`,
  `G_l(u a k) = ‖a_l‖² G_{l+1}(u a k)` with `G_{l+1}(u a k) > 0`. So the logarithm is
  `log ‖a_l‖² = 2 log ‖a_l‖`, and `([F:ℝ]/2) · 2 log ‖a_l‖ = log ‖a_l‖^{[F:ℝ]} = log |a_l|_F`
  (`normalizedDeterminantAbs_apply`; the determinant of a `1 × 1` matrix is its entry).
