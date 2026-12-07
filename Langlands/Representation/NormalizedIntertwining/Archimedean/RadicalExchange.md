# Exchange of the forward and reverse radical integrals over `ℝ` and `ℂ`

This module states `RadicalExchangeFor F` for an `RCLike` field `F` with its Borel σ-algebra,
`RadicalExchangeStatement`, its conjunction for `F = ℝ` and `F = ℂ`, and the auxiliary function
`commonRadicalModulus`. It proves none of them.

## Notation

The notation is that of the module `Basic` of
`Langlands/Representation/NormalizedIntertwining/Archimedean/`. `B` is a block shape of `N`
with blocks of sizes `n_1, …, n_r`, `σ` a permutation of the blocks, `σB = permutedShape B σ`
the shape whose block `i` is block `σ⁻¹ i` of `B`, `w = weylRepresentative F B σ` and
`w' = weylRepresentative F (σB) σ⁻¹` the Weyl representatives, and `t = w' w`.
`n(x) = inversionRadical F B σ x` is the point of `N_σ = U_{σB} ∩ w U⁻ w⁻¹` with coordinates
`x` in the blocks of `σB` that `σ⁻¹` inverts, and `n'(y) = inversionRadical F (σB) σ⁻¹ y` the
corresponding point for `σ⁻¹`. `U_A = A.unipotentSubgroup F` is the unipotent radical of the
standard upper block parabolic `P_A`, `M = B.Levi F` the block Levi of `B` embedded by
`B.leviEmbedding F`, and `K = unitaryCompact F N` (`O(N)` or `U(N)`). `GL_N(F)` and `K` carry
their Borel σ-algebras.

## The modulus

For `m = (m_1, …, m_r) ∈ M` let `m'_i = m_{σ⁻¹ i}`; then `w m w⁻¹` is the block diagonal element
`m'` of the Levi of `σB`. `commonRadicalModulus B σ m` is the product, over the pairs `i < j` of
blocks of `σB` with `σ⁻¹ i < σ⁻¹ j`, of `‖det m'_i‖^{d n'_j} / ‖det m'_j‖^{d n'_i}`, with
`n'_i` the sizes of the blocks of `σB` and `d = dim_ℝ F` (so `‖·‖^d` is the normalized absolute
value of `F`). The pairs with `σ⁻¹ i < σ⁻¹ j` are the blocks of the common radical
`C = U_B ∩ w⁻¹ U_{σB} w`, read in `σB`: conjugation `X ↦ m'_i X m'_j⁻¹` of the `(i, j)` block
multiplies Haar measure by the factor of that pair, so `commonRadicalModulus` is the modulus of
the action of `M` on `C` by conjugation, `|det Ad(m)|_{Lie C}|`.

## The statement

`RadicalExchangeFor F` quantifies over `N`, an additive Haar measure `μ` on `F`, a Haar measure
`μK` on `K`, `B`, `σ`, and a measurable `Ψ : GL_N(F) → ℂ` such that

- `Ψ(c g) = Ψ(g)` for all `g` and all `c ∈ U_B` with `w c w⁻¹ ∈ U_{σB}`, that is, for `c` in the
  common radical `C`;
- `Ψ(m g) = ρ(m) Ψ(g)` for all `g` and `m ∈ M`, with `ρ = commonRadicalModulus B σ`;
- `(k, x) ↦ Ψ(w⁻¹ n(x) w k)` is integrable for `μK` times the product measure `μ^{dim N_σ}` on
  the coordinates of `N_σ`.

It asserts

```
∫_K ∫ Ψ(w⁻¹ n(x) w k) dx dμK(k) = ∫_K ∫ Ψ(t⁻¹ n'(y) t k) dy dμK(k),
```

each coordinate with the measure `μ`.

## Mathematical content

The points `w⁻¹ n(x) w` form the radical `w⁻¹ N_σ w = Ū_B ∩ w⁻¹ U_{σB} w` complementary to `C`
in `w⁻¹ U_{σB} w`, the radical of the parabolic `Q = w⁻¹ P_{σB} w`, which has the same Levi
`M` as `P_B`. The points `t⁻¹ n'(y) t` form the radical complementary to `C` in `U_B`. Both
`P_B` and `Q` give Iwasawa decompositions of `GL_N(F)` with `K`, and Haar measure of
`GL_N(F)` is `dm du dk` in both, with the same constant. A function `Ψ` as above is a function
on `C \ GL_N(F)` covariant under `M` with the modulus of `C`, so `Ψ(g)` times a normalizing
function along the cosets `M C g` integrates over `GL_N(F)` to either side of the identity. It
is the archimedean counterpart of `Langlands.NormalizedIntertwining.integral_exchange_weylCoordinates`
(module `Langlands.Representation.NormalizedIntertwining.WeylCovariantExchange`), which treats a
non-archimedean field, where `K` is open, and states its covariance through the product of two
half moduli. The identity is the step of the proof of the adjoint property of the intertwining
operators in which the order of the two parabolic subgroups is exchanged (Mœglin–Waldspurger
1989, §I.1 (4), printed p. 607).

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
  §I.1 (4), printed p. 607: the adjoint property of the intertwining operators, whose proof uses
  this exchange.
