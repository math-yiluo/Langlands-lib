# From adapted coordinates back to the original coordinates

For polynomials `u`, `w_1, …, w_d` on `ℂ^n`, `graphHom u w` is the substitution
`ℂ[(u, w), x] → ℂ[x]` that sends the variables to `u`, `w_i` and `x_j`. A prime ideal `P` of
`ℂ[x]` pulls back to a prime ideal whose zero locus is the graph of `(u, w)` over the zero locus
of `P`.

## Main results

- `aeval_mvOfPoly`, `aeval_toBig`, `aeval_toBigX`, `aeval_wPoly`: substituting into
  `mvOfPoly p`, `toBig p`, `toBigX j p` and `wPoly δ` evaluates `p` after substituting into its
  coefficients.
- `mem_map_of_adapted`: the prime case from adapted data. Let `u`, `w` vanish at the origin. Let
  `m`, `μ_j` be monic with `m(w, u)`, `μ_j(w, x_j)` and `δ(w) x_j - q_j(w, u)` in `P`, and
  `δ(w) ∉ P`. Assume `m(c, ·)` has simple roots where `δ(c) ≠ 0`, every polynomial in `(u, w)`
  lying in `P` vanishes on `m = 0`, and the origin is the only point of the zero locus of `P` with
  `u = 0` and `w = 0`. Then every convergent series vanishing on the zero locus of `P` near the
  origin lies in `P O`.

  Proof: apply `mem_map_of_graph` to the pulled-back prime ideal and the renamed series. Then
  compose with the polynomial map `x ↦ (u x, w x, x)` (`map_analyticCompHom_le`).
