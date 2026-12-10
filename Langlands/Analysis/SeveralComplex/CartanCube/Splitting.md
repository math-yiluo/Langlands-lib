# Multiplicative splitting near the identity for a real cut of a cube

Module `Langlands.Analysis.SeveralComplex.CartanCube.Splitting`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

The norm estimates are stated in a normed algebra `𝔄`; the results on cuts of cubes in `σ → ℂ` assume the coordinate type `σ` finite (`[Fintype σ]`).

`𝔄` is a complex normed algebra with `‖1‖ = 1`, complete for the main results; the case of
interest is the algebra of continuous linear endomorphisms of `Fin N → ℂ` with `N ≥ 1`, i.e.
of square matrices of positive size (for `N = 0` the identity is zero and `‖1‖ = 0`). For a cube `Q`, a coordinate `j` and `(Q.lo j).re ≤ t ≤ (Q.hi j).re`, write
`X' = Q.cutLeft j t`, `X'' = Q.cutRight j t` and `S = Q.slice j t` (module `Cube`).

## Results

- `exists_mul_split` (**Cartan's splitting lemma near the identity**). For every `δ > 0` there is
  `ε > 0` such that every `g : (σ → ℂ) → 𝔄` complex differentiable on `S.thick δ` with
  `‖g z - 1‖ ≤ ε` there factors as `g = g' * g''` on `S.thick (δ / 2)`, where `g'` is complex
  differentiable with invertible values on `X'.thick (δ / 2)` and `g''` is complex
  differentiable with invertible values on `X''.thick (δ / 2)`.
- `norm_one_sub_mul_mul_one_add_sub_one_le`: if `‖x‖, ‖y‖ ≤ α ≤ 1/2`, then
  `‖(1 - x)(1 + (x - y))(1 + y) - 1‖ ≤ 4α²`.
- `exists_tendstoUniformlyOn_of_norm_succ_sub_le` (`𝔄` complete): if `P : ℕ → X → 𝔄` satisfies
  `P 0 = 1` and `‖P (n+1) x - P n x‖ ≤ 2⁻ⁿ/8 · ‖P n x‖` on `T`, then `P` converges uniformly on `T` to a map `L`
  with `‖L x - 1‖ ≤ 1/2` on `T`.
- `isUnit_of_norm_sub_one_lt`: an element within distance `< 1` of `1` is a unit.

## Proofs

This is Cartan's lemma on holomorphic matrices (H. Cartan, *Sur les matrices holomorphes de n
variables complexes*, J. Math. Pures Appl. 19 (1940); Gunning–Rossi, *Analytic functions of
several complex variables*, Chapter VI.E), proved by iterating the additive splitting
`exists_cousin_split`. With `ℓ` the height of the `j`-th rectangle and `K = 4δ + ℓ`, take
`ε = δ² / (512 K²)`. On the shrinking neighbourhoods `S.thick d_k`, `d_k = δ/2 + (δ/2) 2⁻ᵏ`,
write `g_k - 1 = a'_k - a''_k` by the Cousin splitting with loss `η = d_k - d_{k+1}`, and put
`g_{k+1} = (1 - a'_k) g_k (1 + a''_k)`. The quadratic estimate gives `‖g_k - 1‖ ≤ ε 8⁻ᵏ` and
`‖a'_k‖, ‖a''_k‖ ≤ 2⁻ᵏ/8` by induction. The products `P'_n = (1 - a'_{n-1}) ⋯ (1 - a'_0)` and
`P''_n = (1 + a''_0) ⋯ (1 + a''_{n-1})` converge uniformly on `X'.thick (δ/2)` and
`X''.thick (δ/2)` to maps within distance `1/2` of `1`, which are holomorphic
(`differentiableOn_of_tendstoUniformlyOn`) and invertible. Since `P'_n g P''_n = g_n → 1` on
`S.thick (δ/2)`, `g = g' g''` with `g' = P'⁻¹` and `g'' = P''⁻¹`.
