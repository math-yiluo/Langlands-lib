# Borel weights of principal series vectors on block Levi elements

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviWeightBound`.

Let `F` be `ℝ` or `ℂ` (`RCLike F`), `d = [F : ℝ]` (`Module.finrank ℝ F`), and let `K = U(N)` be the
unitary group (`unitaryCompact F N`). Every `g ∈ GL_N(F)` has an Iwasawa decomposition
`g = a u k` with `a` diagonal, `u` upper unitriangular and `k ∈ K`. The module `BorelFlatWeight`
defines the Gram-determinant logarithms `L_l = BorelFlatWeight.logWeight l : GL_N(F) → ℝ`,
canonical functions of `g` with `L_l(u a k) = log |a_l|^d` for every such decomposition.

This module bounds `K`-finite vectors of a principal series induced from characters of the
diagonal torus by an explicit weight in the `L_l`, and then bounds this weight on elements
`y · m · κ` where `y` lies in the compact block Levi, `m` in a block Levi and `κ ∈ K`. The result
is `∏_i |det m_i|^{β_i}` times a power of the height of `m`. These are elementary estimates in
Iwasawa coordinates, used to dominate intertwining integrals of principal series vectors restricted
to a block Levi.

Norms on `M_N(F)` are the `ℓ^∞` operator norms of `open scoped Matrix.Norms.Operator`. The height
is the Library's `unitHeight g = max 1 (max ‖g‖ ‖g⁻¹‖)`. The normalized absolute value
`normalizedDeterminantAbs F n m = |det m|^d` is written `‖det m‖_F` below.

## Main definitions

- `blockDiagonalUnits B d`: for a block shape `B` and diagonals `d i : Fin (B.size i) → Fˣ` of the
  blocks, the diagonal `Fin N → Fˣ` obtained by concatenating them along the standard coordinates
  `B.index i q`.
- `borelWeight r A g = exp (∑_l (r_l L_l(g) + A_l |L_l(g)|))` for real exponents `r, A : Fin N → ℝ`.

## Main statements

- `norm_entry_le_opNorm`: `|A_{ij}| ≤ ‖A‖`.
- `exists_norm_unitaryCompact_le n`: there is `C ≥ 1` with `‖k‖ ≤ C` for all `k ∈ U(n)`.
- `norm_iwasawaDiagonal_le`: if `u` is upper unitriangular, then `|a_q| ≤ ‖a u k‖ ‖k⁻¹‖`.
- `norm_inv_iwasawaDiagonal_le`: if `u` is upper unitriangular, then
  `|a_q⁻¹| ≤ ‖k‖ ‖(a u k)⁻¹‖`.
- `abs_log_le_log_of_le`: `|log x| ≤ log M` when `0 < x`, `x ≤ M` and `x⁻¹ ≤ M`.
- `leviEmbedding_mem_upperUnipotent`: the block diagonal embedding of upper unitriangular blocks
  is upper unitriangular.
- `blockDiagonalUnits_index`: `blockDiagonalUnits B d (B.index i q) = d i q`.
- `exists_blockIwasawa B m`: for `m = (m_i)` in the block Levi there are block diagonals `d`, an
  upper unitriangular `u` and `k ∈ K` with `emb(m) = diag(blockDiagonalUnits B d) · u · k`, and
  `|det m_i| = ∏_q |d i q|` for every block `i`.
- `logWeight_diagonalUnits_mul`: `L_l(diag(a) u k) = d · log |a_l|` for upper unitriangular `u`
  and `k ∈ K`.
- `borelWeight_nonneg`, `one_le_finrank_real` (`1 ≤ d`), and `rpow_le_exp_abs_log`:
  `x^α ≤ exp (|α| |d log x|)` for `x > 0`.
- `normalizedDeterminantAbs_singletonLevi`: `‖singletonLevi F a l‖_F = |a_l|^d`.
- `exists_norm_le_borelWeight`: let `π` be a family of `N` one-dimensional blocks on the singleton
  shape whose `K`-finite vectors are the multiples of functions `χ_l` with `χ_l(1) = 1` and
  `‖χ_l(singletonLevi F a l)‖ ≤ C_χ |a_l|^{α_l}`. Then every `f ∈ inducedKFinite π s` satisfies
  `‖f g‖ ≤ C · borelWeight (Re s_l + ρ_l) |α_l| g` for all `g`, where `ρ_l` is the Library's
  `blockHalfExponent (singletons N).size l`.
- `exists_borelWeight_le B`: there is `C ≥ 1`, depending only on `N` and `F`, such that for all
  real `β_i` (per block), `e_l` and `A_l ≥ 0` (per coordinate), all `m` in the block Levi, all
  `y ∈ compactLevi F B` and all `κ ∈ K`,

  `borelWeight (β_{block(l)} + e_l) A (y · emb(m) · κ) ≤ ∏_i ‖det m_i‖_F^{β_i} ·
  (C · unitHeight(emb(m)))^{d ∑_l (|e_l| + A_l)}`,

  where `block(l) = B.coordinateBlock l` is the block containing the coordinate `l`.

## Proofs

The two Iwasawa diagonal bounds read off a diagonal entry: `(a u k) k⁻¹ = a u` has `(q, q)` entry
`a_q` because `u` is unitriangular, and `k (a u k)⁻¹ = u⁻¹ a⁻¹` has `(q, q)` entry `a_q⁻¹`. An
entry is bounded by the `ℓ^∞` operator norm (`norm_entry_le_opNorm`), and the norm is
submultiplicative. The uniform bound on `U(n)` comes from its compactness.

`exists_blockIwasawa` applies the Library's Iwasawa decomposition
`PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact` to each block
`m_i = diag(d_i) u_i k_i`. It then embeds block-diagonally: the block embedding is a homomorphism,
sends diagonals to the concatenated diagonal (`Jacquet.leviEmbedding_diagonalUnits`), unitriangular
blocks to a unitriangular matrix (`leviEmbedding_mem_upperUnipotent`) and unitary blocks to a
unitary matrix. The determinant identity follows from `|det k_i| = 1` and `det u_i = 1`.

`logWeight_diagonalUnits_mul` rewrites `diag(a) u k = (diag(a) u diag(a)⁻¹) · diag(a) · k`, an
Iwasawa decomposition in the form of `BorelFlatWeight.logWeight_iwasawa` with the unipotent factor
on the left, and evaluates the normalized determinant of the singleton entry `a_l`.

`exists_norm_le_borelWeight`: write `g = diag(a) u k`. By the Library's compact-picture formula
`PrincipalSeries.apply_leviEmbedding_mul_mul`, we have `f(g) = ∏_l ‖a_l‖_F^{s_l + ρ_l} χ_l(a_l) f(k)`.
The factor `|f(k)|` is bounded by the maximum of `|f|` on the compact `K`, since `f` is continuous.
Each factor `|a_l|^{d(Re s_l + ρ_l)} |χ_l(a_l)|` is at most
`max(C_χ, 0) · exp ((Re s_l + ρ_l) L_l(g) + |α_l| |L_l(g)|)`, by `rpow_le_exp_abs_log` and
`L_l(g) = d log |a_l|`. Multiplying the `N` factors gives the claim with
`C = max(sup_K |f|, 0) · max(C_χ, 0)^N`.

`exists_borelWeight_le`: take `C = C_K^3`, where `C_K ≥ 1` bounds `U(N)`. Write
`y = emb(k₁)` with `k₁` blockwise unitary, and decompose the block Levi element `k₁ m` by
`exists_blockIwasawa` as `emb(k₁ m) = diag(D) u k`, where `D = blockDiagonalUnits B d`. Then
`y emb(m) κ = diag(D) u (k κ)`, so `L_l(y emb(m) κ) = d log |D_l|`. With `H = unitHeight(emb(m))`,
the norms of `y emb(m) κ` and of its inverse are at most `C_K · H · C_K`, so the two Iwasawa
diagonal bounds give `|D_l|, |D_l|⁻¹ ≤ C_K^3 H`, that is, `|log |D_l|| ≤ log (C_K^3 H)`. Split the
exponent of the weight:

- The `β` part sums block by block to `∑_i β_i log ‖det m_i‖_F`. Here
  `∑_{q} d log |d i q| = log ‖det (k₁ m)_i‖_F = log ‖det m_i‖_F`, since `|det k₁_i| = 1`.
- Each remaining term `e_l L_l + A_l |L_l|` is at most `d (|e_l| + A_l) log (C_K^3 H)`.

Exponentiating gives the stated product, using `x^c = exp (c log x)` for `x > 0`.
