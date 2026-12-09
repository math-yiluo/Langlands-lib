# Smooth triangular factorization and smooth roots near the identity

The module `Langlands.Covering.KazhdanPatterson.KPArchimedeanLU` proves two consequences of the
inverse function theorem for matrices over a real normed commutative algebra `R` (for instance
`ℝ`, `ℂ` or a finite product of them). They are used for the smoothness of the local factors at
the infinite places in `KPArchimedeanCell`. "Smooth" means `C^∞` over `ℝ`. All declarations are
in the namespace `Langlands.KazhdanPatterson`.

## Inverse function theorem on a neighbourhood

- `exists_contDiffOn_localInverse` (theorem): a smooth map `f` between real Banach spaces whose
  derivative at `a` is a continuous linear equivalence has a local inverse `g` defined and smooth
  on an open neighbourhood `V` of `f a`, with `g (f a) = a` and `f (g y) = y` for `y ∈ V`. The
  proof takes the open partial homeomorphism `ContDiffAt.toOpenPartialHomeomorph` of Mathlib and
  restricts its target to the points whose preimage lies in the open set where the derivative of
  `f` is invertible; there the inverse is smooth at every point.

## Triangular factorization near the identity

Here `R` is moreover finite-dimensional over `ℝ`.

- `upperPart`: the continuous linear map taking a matrix to its upper triangular part, diagonal
  included (`upperPart_apply`); the strictly lower part of `A` is `A - upperPart A`.
- `upperLowerProduct A = (1 + upperPart A) (1 + (A - upperPart A))`. It is smooth
  (`contDiff_upperLowerProduct`), equal to `1` at `A = 0` (`upperLowerProduct_zero`), and its
  derivative at `0` is the identity (`hasFDerivAt_upperLowerProduct`): the derivative of
  `(1 + X)(1 + Z)` at `X = Z = 0` is `X + Z`.
- `exists_upper_lower_near_one` (theorem): there are maps `X`, `Z` on matrices, smooth on an open
  neighbourhood of `1` and equal to `0` at `1`, such that for `y` in that neighbourhood `X y` is
  upper triangular, `Z y` is strictly lower triangular and `y = (1 + X y) (1 + Z y)`. They are the
  two parts of the local inverse of `upperLowerProduct` at `0`.

## Roots near `1`

Here `R` is a complete real normed commutative algebra.

- `exists_root_near_one` (theorem): for `N ≠ 0` there are an open neighbourhood `V` of `1` and a
  map `ρ : R → R`, smooth on `V`, with `ρ 1 = 1` and `ρ(t)^N = t` for `t ∈ V`. It is obtained
  from the local inverse of `s ↦ N⁻¹ s^N` at `1`, whose derivative there is the identity.
