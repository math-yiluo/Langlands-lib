# The analytic Nullstellensatz for prime polynomial ideals in adapted coordinates

Variables `Fin (d + 1) ⊕ Fin n`: `Sum.inl 0` is `u`, the `Sum.inl (Fin.succ i)` are `w`, and the
`Sum.inr j` are `x`. For a polynomial `p` in one variable over `ℂ[w]`:

- `toBig p` is `p(w, u)`;
- `toBigX j p` is `p(w, x_j)`;
- `wPoly δ` is `δ(w)`.

## Main result

`mem_map_of_core`. Let `P` be a prime ideal containing

- `m(w, u)`;
- equations `μ_j(w, x_j)`;
- relations `δ(w) x_j - q_j(w, u)`;

with `δ(w) ∉ P`, and with `m(0, ·)` and the `μ_j(0, ·)` nonzero. Assume:

- `m(c, ·)` has simple roots where `δ(c) ≠ 0`;
- near the origin, points of the hypersurface `m = 0` with `δ ≠ 0` lift to points of the zero
  locus of `P` arbitrarily close to the origin (hypothesis `hlift`).

Then every convergent series `G` vanishing on the zero locus of `P` near the origin lies in
`P O`.

## Proof

The argument follows the classical proof of the prime case of Rückert's Nullstellensatz through
a primitive element and the discriminant, applied here to the extension of a prime ideal of
polynomials.

1. Divide `G` by the `toBigX j (μ j)`, which are regular in the `x_j`
   (`exists_eq_sum_mul_add_of_regular`). The remainder is a combination of monomials `x^α` with
   bounded exponents and coefficients series in `(u, w)` (`eq_sum_xMono_mul_rename`).
2. Since `δ^{|α|} x^α ≡ q^α` modulo `P`, `δ^N G` is congruent modulo `P O` to a series `S₁` in
   `(u, w)` (`sub_mem_of_core`, `IsInExtension`).
3. Divide `S₁` by `m` to get a remainder `S` of degree `< e` in `u`.
4. `S` vanishes on the points of `m = 0` with `δ ≠ 0` near the origin, by lifting those points
   to the zero locus of `P`. Root counting (`eq_zero_of_forall_root`) gives `S = 0`.
5. Cancel `δ^N`, which lies outside `P` (`mem_map_of_mul_mem_map`).
