# The Hermitian form of Appell–Humbert data and periodic entire functions

This module proves elementary properties of `appellHumbertHermitian E` and
`appellHumbertFactor E α`, defined in `ComplexAppellHumbertStatement`, and the
constancy of entire functions on `ℂ^d` invariant under a full lattice. Here `E` is a
real bilinear form on `ℂ^d` and `H = appellHumbertHermitian E`, so
`H(x, y) = E(i x, y) + i E(x, y)`.

## The form `H`

- `appellHumbertHermitian_add_left`, `_real_smul_left`, `_I_smul_left` and
  `_smul_left`: `H(x, y)` is complex linear in `x`, for every real bilinear `E`.
  Complex homogeneity follows from real homogeneity and `H(i x, y) = i H(x, y)`,
  which holds because `E(i i x, y) = −E(x, y)`.
- `appellHumbertHermitian_real_smul_right`: `H(x, y)` is real homogeneous in `y`.
- `appellHumbertHermitian_nsmul_left` and `_nsmul_right`: `H(n x, y) = n H(x, y)`
  and `H(x, n y) = n H(x, y)` for natural numbers `n`.
- `appellHumbertHermitian_zero_left`: `H(0, y) = 0`.
- `appellHumbertHermitianLeft y` is the complex linear form `x ↦ H(x, y)`, and
  `differentiable_appellHumbertHermitian_left` records that it is entire.
- `appellHumbertHermitian_sub_swap`: if `E` is alternating and
  `E(i x, i y) = E(x, y)`, then `H(x, y) − H(y, x) = 2i E(x, y)`. This is the
  relation `Im H = E` for the Hermitian form `H`, written without complex
  conjugation.

## The factor of automorphy

- `appellHumbertFactor_add`: for `e_l(z) = α(l) exp(π H(z, l) + (π/2) H(l, l))`,
  `e_l(z + y) = e_l(z) · exp(π H(y, l))`. This follows from the additivity of `H`
  in its first argument.

## Periodic entire functions

- `eq_of_differentiable_of_periodic`: let `Λ ⊂ ℂ^d` be a discrete subgroup that
  spans `ℂ^d` over `ℝ` (`IsZLattice ℝ Λ`). An entire function `G` with
  `G(z + l) = G(z)` for all `l ∈ Λ` is constant. The proof takes a `ℤ`-basis of
  `Λ`, which is an `ℝ`-basis of `ℂ^d` (`Module.Basis.ofZLatticeBasis`). Every value
  of `G` is attained on the fundamental domain of this basis (`ZSpan.fract`). That
  domain has compact closure, so `G` is bounded. Liouville's theorem
  (`Differentiable.apply_eq_apply_of_bounded`) then shows that `G` is constant.

## Sources

The form `H` and the factor `e_l(z)` are those of D. Mumford, *Abelian Varieties*
(Oxford University Press, 1970), §2, printed pp. 19–20 (literature ID
`mumford-abelian-varieties-full-scan`, PDF pp. 14–15). The constancy of periodic
entire functions is the standard consequence of Liouville's theorem. The proofs
here are elementary.
