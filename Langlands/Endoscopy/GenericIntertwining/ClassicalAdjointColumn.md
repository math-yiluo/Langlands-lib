# Isometries with a prescribed isotropic first column

The module `Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointColumn`
proves the second half of one step of the triangularization of a block diagonal
element of a classical dual group: an isotropic vector of the kind produced by
`exists_isotropic_eigen`
(`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointIsotropic`) is the
first column of a block diagonal isometry of determinant one. Conjugating by
this isometry makes the first column of the element a multiple of the first
basis vector. Together with the isotropic eigenvector this replaces, by
explicit matrices, the use made in Appendix A.6 of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin (arXiv:2410.13504v3, pp. 151–156) of the
fact that an element of the dual Levi subgroup may be conjugated into a Borel
subgroup of it.

All declarations are in the namespace
`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint.AntiForm` and use the
notation of `Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointForm`:
`Signs (d + 2)` and `bil S` (the antidiagonal `ε`-symmetric form, with
coefficients `S.s` and sign `S.ε`), `Iso S M`, `classSpace c γ`, the signed
permutation matrices `sperm π σ` (sending `e j` to `σ j • e (π j)`), the inner
coordinates `inner j` (all coordinates other than `0` and `last`), and
`Blocks c false M` from
`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointParameter`. Throughout,
`c : Fin (d + 2) → T` are classes in an additive group with `c a.rev = -c a`.

## Vectors with nonzero first coordinate

* `zero_ne_inner`, `last_ne_inner`, `last_ne_zero'` are the inequalities
  between `0`, `last` and the inner coordinates in the form used here.
* `kappa S f j = bil S f (e j) / (f 0 * S.s 0)`.
* `lowerOf S f` is the lower triangular matrix with first column `f`, inner
  columns `e j - kappa S f j • e last` and last column `(f 0)⁻¹ • e last`
  (`lowerOf_col_zero`, `lowerOf_col_inner`, `lowerOf_col_last`).
* `iso_lowerOf`: if `f 0 ≠ 0` and `bil S f f = 0`, then `lowerOf S f` is an
  isometry. Its columns pair as the basis vectors do: `e last` pairs only with
  `e 0`, `bil S f (e last) = f 0 * S.s 0`, and `kappa` is chosen so that the
  inner columns are orthogonal to `f`; the proof checks the entries of
  `(lowerOf S f)ᵀ * gramOf S * lowerOf S f` column by column.
* `det_lowerOf`: if `f 0 ≠ 0`, the determinant is `1` (lower triangular with
  diagonal `f 0, 1, …, 1, (f 0)⁻¹`).
* `blocks_lowerOf`: if `f ∈ classSpace c (c 0)`, then `lowerOf S f` is block
  diagonal. The only entries to check are the `kappa` entries in the last row;
  if `kappa S f (inner j) ≠ 0`, then `f (inner j).rev ≠ 0`, so
  `c (inner j).rev = c 0` and `c (inner j) = -c 0 = c last`.
* `exists_conj_of_ne_zero`: an isotropic `f ∈ classSpace c (c 0)` with
  `f 0 ≠ 0` is the first column `g *ᵥ e 0` of an invertible `g` which is an
  isometry of determinant one with `Blocks c false g` (namely `lowerOf S f`).

## Transpositions compatible with `rev`

For `u w a : Fin n`:

* `rev_swap`: `(swap u w a).rev = swap u.rev w.rev a.rev`.
* `swap_rev_comm`: `swap u u.rev` commutes with `rev`; `swap_rev_cases`: it
  sends every `a` to `a` or `a.rev`.
* `class_swap`: if `c u = c w`, then `c (swap u w a) = c a`.
* `swap_swap_comm`: transpositions of disjoint pairs commute.
* `double_rev_comm`: if `u ≠ u.rev`, `u ≠ w.rev`, `w ≠ u.rev` and
  `w ≠ w.rev`, then `swap u w * swap u.rev w.rev` commutes with `rev`.
* `mul_rev_cases`: if `π` and `π'` send every `a` to `a` or `a.rev` and `π`
  commutes with `rev`, then `π * π'` sends every `a` to `a` or `a.rev`.

## Signed permutations moving a nonzero coordinate to the front

* `s_of_rev_cases`: for `ε = 1`, `S.s (π a) = S.s a` whenever `π a` is `a` or
  `a.rev`.
* `sign_swap_complex`: a transposition has sign `-1`, read in `ℂ`.

Each of the following four lemmas produces `π` and `σ` such that `sperm π σ` is
an isometry of determinant one with `Blocks c false (sperm π σ)` and
`(sperm π σ *ᵥ f) 0 ≠ 0`:

* `sperm_double`: `f ∈ classSpace c (c 0)` and `f (inner b) ≠ 0` for an inner
  coordinate with `b ≠ b.rev`. With `p = inner b`,
  `π = swap 0 p * swap last p.rev`, and `σ` equal to `S.s 0 / S.s p` at
  `last`, `S.s p / S.s 0` at `p.rev` and `1` elsewhere. The classes are
  preserved since `c p = c 0`.
* `sperm_alt`: `ε = -1`, `c 0 = 0` and `f last ≠ 0`; `π = swap 0 last` and
  `σ` equal to `ε` at `last` and `1` elsewhere.
* `sperm_pair`: `ε = 1`, `c 0 = 0`, `f last ≠ 0` and an inner `p = inner b`
  with `b ≠ b.rev` and `c p = 0`; `π = swap 0 last * swap p p.rev` and
  `σ = 1`.
* `sperm_middle`: `ε = 1`, `c 0 = 0`, `f last ≠ 0` and a middle coordinate
  `inner b` with `b = b.rev`; `π = swap 0 last` and `σ` equal to `-1` at
  `inner b` and `1` elsewhere.

`exists_sperm` combines them: let `f ≠ 0` be isotropic in `classSpace c (c 0)`
with `f 0 = 0`, let `T` have no elements of order two, and assume the case
condition of `exists_isotropic_eigen` (if `ε ≠ -1`, `c 0 = 0` and no inner
coordinate has class `0`, then `f 0 ≠ 0`). If `f (inner b) ≠ 0` for some
`b ≠ b.rev`, `sperm_double` applies. Otherwise `f` vanishes at every inner
coordinate: at a middle coordinate `m` (there is at most one) because
`bil S f f` reduces to the single term `f m * S.s m * f m`. Hence
`f last ≠ 0`, so `c last = c 0`, `c 0 = -c 0` and `c 0 = 0`. If `ε = -1`,
`sperm_alt` applies; otherwise `ε = 1`, the case condition gives an inner
coordinate of class `0`, and `sperm_middle` or `sperm_pair` applies according
as it is the middle one or not.

## The conjugating isometry

`exists_conj_of_isotropic`: let `T` have no elements of order two, and let
`f ≠ 0` be isotropic in `classSpace c (c 0)` and satisfy the case condition
above. Then there is an invertible `g`, an isometry of determinant one with
`Blocks c false g`, whose first column `g *ᵥ e 0` is `f`. If `f 0 ≠ 0`, this is
`exists_conj_of_ne_zero`. Otherwise `exists_sperm` gives a signed permutation
`R` with `(R *ᵥ f) 0 ≠ 0`; the vector `R *ᵥ f` is again isotropic and of class
`c 0` (`bil_mulVec`, `mulVec_mem_classSpace`), `exists_conj_of_ne_zero` gives
`g'` with first column `R *ᵥ f`, and `g = R⁻¹ * g'`.
