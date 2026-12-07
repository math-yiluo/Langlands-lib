# Derivatives of principal-series functions on the maximal compact subgroup

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesCompactWords`,
namespace `Langlands.NormalizedIntertwining.Archimedean.CompactWords`.

Throughout, `F` is `ℝ` or `ℂ` (any `RCLike F`), `G = GL_N(F)` (`Langlands.GeneralLinear N F`),
`K = unitaryCompact F N` (the unitary matrices of `G`), and `principalSeries F N χ` is the smooth
minimal principal series: smooth `h : G → ℂ` with `h(b g) = χ(b) h(g)` for `b = a u` with `a`
diagonal and `u` upper unipotent. For a word `Xs = [X_1, …, X_l]` of matrices,
`iteratedRightDerivative F Xs h = R(X_1) ⋯ R(X_l) h`, where `R(X)` is the right derivative
`R(X) h (g) = d/dt h(g exp(tX))|_{t=0}`.

## Main result

`exists_compactWordBound χ Xs`: for every word `Xs` of real matrix directions there are a finite
set `S` of words, containing the empty word `[]`, all of whose letters are skew-Hermitian
(`Xᴴ = -X`), and a constant `C ≥ 0`, such that for every `h ∈ principalSeries F N χ` and every
real `B`,

  if `‖R(D) h (k)‖ ≤ B` for all `D ∈ S` and `k ∈ K`, then `‖R(Xs) h (k)‖ ≤ C · B` for all `k ∈ K`.

The set `S` and the constant `C` depend only on `χ` and `Xs`, not on `h`. So on `K` every
derivative of a principal-series function along the whole Lie algebra `𝔤𝔩_N(F)` is controlled by
derivatives along the Lie algebra of `K` alone.

`exists_compactWordBound_finset χ W` gives the same for a finite set `W` of words at once: one set
`S` (the empty word together with the union of the sets for the words of `W`) and one constant
(the sum of the constants). Its proof uses that `B ≥ 0`, which follows from `[] ∈ S` and
`1 ∈ K`.

## Definitions

- `lowerPart Z`: the strictly lower triangular part of `Z`, an `ℝ`-linear map.
- `skewPart Z = lowerPart Z - (lowerPart Z)ᴴ`, a skew-Hermitian matrix (`skewPart_conjTranspose`).
- `upperPart Z = Z - skewPart Z`, an upper triangular matrix (`upperPart_apply_of_lt`), with
  `upperPart Z + skewPart Z = Z` (`upperPart_add_skewPart`). This is the decomposition
  `𝔤𝔩_N(F) = 𝔟 + 𝔨` of the Lie algebra into upper triangular and skew-Hermitian matrices that
  underlies the Iwasawa decomposition `G = B K`.
- `compactSubmodule F N`: the real subspace of skew-Hermitian matrices, the Lie algebra of `K`.
- `compactBasis F N`: a basis of it over `ℝ` (`Module.finBasis`), and `compactDirection F N a` its
  basis vectors as matrices (`compactDirection_conjTranspose`).

## Proof

1. *Left equivariance along upper triangular directions* (`exists_left_upper`). For an upper
   triangular `U` and `t` near `0`, the matrix `1 + tU` is invertible with nonzero diagonal and
   factors as a diagonal matrix times an upper unipotent one (`upperUnipotentOfStrict`). Hence there
   is a scalar function `c(t)`, the character `principalSeriesCharacter` evaluated on the diagonal
   entries `1 + t U_ii`, with `h̃((1 + tU) g) = c(t) h(g)` for every principal-series `h`
   (`h̃` is `unitsExtension h`, the extension of `h` to all matrices).
2. *Upper triangular derivatives* (`fderiv_upper_mul`). Differentiating step 1 at `t = 0` for two
   principal-series functions `h`, `h₀` gives `Dh̃(g)[U g] · h₀(g₀) = h(g) · Dh̃₀(g₀)[U g₀]`. So,
   fixing `h₀` and `g₀` with `h₀(g₀) ≠ 0`, the left derivative of `h` along `U` at `g` equals
   `h(g) · c_U` with `c_U = Dh̃₀(g₀)[U g₀] / h₀(g₀)` independent of `h`.
3. *First order* (`exists_first_order_bound`). For `k ∈ K` put `Z = k X kᴴ` and
   `W = kᴴ · skewPart(Z) · k`, a skew-Hermitian matrix. Since `k kᴴ = kᴴ k = 1`,
   `k X = upperPart(Z) k + k W`, so
   `R(X) h (k) = Dh̃(k)[k X] = h(k) · c_{upperPart(Z)} + ∑_a w_a(k) R(compactDirection a) h (k)`,
   where `w_a(k)` are the coordinates of `W` in `compactBasis`. The coefficients `c_{upperPart(Z)}`
   and `w_a(k)` are continuous in `k`, hence bounded on the compact set `K`
   (`isCompact_unitaryCompact`). This bounds `‖R(X) h (k)‖` by a constant times
   `‖h(k)‖ + ∑_a ‖R(compactDirection a) h (k)‖`. If every principal-series function vanishes
   identically, `R(X) h` is itself principal series and vanishes, and the bound holds with
   constant `0`.
4. *Commutation* (`iteratedRightDerivative_cons_eq`). From `R(Y) R(X) - R(X) R(Y) = R(YX - XY)`
   (`rightDerivative_commutator`),
   `R(Y) R(X_1) ⋯ R(X_m) f = R(X_1) ⋯ R(X_m) R(Y) f + ∑_i R(X_1) ⋯ R([Y, X_i]) ⋯ R(X_m) f`,
   where the `i`-th term replaces `X_i` by `Y X_i - X_i Y`.
5. *Induction on the length of the word* (`exists_compactWordBound`). For `X :: Xs`, step 3 applied
   to the principal-series function `R(Xs) h` (`iteratedRightDerivative_mem_principalSeries`)
   bounds `R(X) R(Xs) h` on `K` by `R(Xs) h` and the `R(compactDirection a) R(Xs) h`. By step 4,
   `R(compactDirection a) R(Xs) h = R(Xs) R(compactDirection a) h + ∑_i R(Xs with X_i replaced) h`.
   Each word on the right has length `|Xs|`, and `R(compactDirection a) h` is again principal
   series, so the induction hypothesis applies to each. The set `S` collects the sets for `Xs`,
   for the words `Xs` with a letter replaced, and the words `D ++ [compactDirection a]` for `D`
   in the set for `Xs`, which bound `R(D) R(compactDirection a) h`
   (`iteratedRightDerivative_append_singleton`). All their letters are skew-Hermitian.

Auxiliary results: `rightDerivative_zero_fun`, `contMDiff_finsetSum_fun`,
`rightDerivative_finsetSum` (right derivatives commute with finite sums of smooth functions), and
`iteratedRightDerivative_cons`.

## Provenance

Internal to the Library. The decomposition of a matrix as an upper triangular plus a
skew-Hermitian matrix is the Lie algebra form of the Iwasawa decomposition `G = B K`; reducing
derivatives along `𝔤` on `K` to derivatives along `𝔨` for functions in an induced representation
is the standard argument showing that the topology of the smooth principal series is determined
by its restriction to `K`.
