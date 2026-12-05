# Transfer factors of cyclic automorphic induction on a block Levi subgroup

Module `Langlands.BaseChange.CyclicInductionLeviTransferFactor`. Its theorem
`cyclicInductionLeviTransferFactor` proves `CyclicInductionLeviTransferFactorStatement.{u, v}`
(module `Langlands.BaseChange.CyclicInductionLeviTransferFactorStatement`) at both universe
parameters, with no hypotheses beyond those of the statement. The helper lemmas live in the
namespace `Langlands.BaseChange.LeviTransferFactor`.

## Source

Henniart–Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine angew.
Math. 645 (2010), 3.6, printed pp. 57–58, which makes precise Lemma 1 of Henniart–Herb,
*Automorphic induction for GL(n)*, Duke Math. J. 78 (1995), §4.6, printed p. 150. The
transfer factor is that of Henniart–Herb 3.2–3.3 (`inductionTransferFactor`, the product of
`inductionTransferFactorOne` and `inductionTransferFactorTwo`). The Lean proof follows the
route sketched in the statement's Markdown: the two factors are compared separately and the
comparisons are multiplied.

## Setting and notation

`E/F` is a finite extension of nonarchimedean local fields, `σ = σ₀` an `F`-automorphism of `E`
of order `d` with fixed field `F`, `b` an `F`-basis of `E`, `B = (m₁, …, m_r)` a block shape of
`m` and `γ = (γ₁, …, γ_r) ∈ B.Levi E`. The normalizations are elements `e_s ∈ E^×` (`e_s ≠ 0`)
with `σ e_s = (-1)^{m_s(d-1)} e_s`, an element `h ∈ F^×` and `e₀ = h e₁ ⋯ e_r`, and `κ` is a
character of `F^×` whose kernel is the norm subgroup `N_{E/F}(E^×)`. Write `P_s` for the characteristic polynomial of `γ_s`,
`σ^i P_s` for its image under `σ^i` (`conjCharpoly B σ γ s i`) and
`r(s, t, i, j) = Res(σ^i P_s, σ^j P_t)` (`blockResultant B σ γ s t i j`). The Library's
`cyclicResultantProduct σ d g` is `Δ̃(g) = ∏_{i<j} Res(χ_{σ^i g}, χ_{σ^j g})`.

## Regularity

`isRegularSemisimple_of_restriction`: the hypothesis that the image
`restrictionEmbedding b m (B.leviEmbedding E γ)` is regular semisimple in `GL_{md}(F)` implies

- that `B.leviEmbedding E γ` is regular semisimple in `GL_m(E)`: this is the case `i = 0` of
  `separable_charpoly_entrywiseAut_of_regular_restriction`;
- that each `restrictionEmbedding b m_s γ_s` is regular semisimple: by
  `restrictionEmbedding_leviEmbedding_eq` below the image is block diagonal with these blocks,
  and the blocks of a regular semisimple block diagonal element are regular semisimple
  (`isRegularSemisimple_block`).

## The image of a block diagonal element

`restrictionEmbedding_leviEmbedding_eq`: for `d > 0`,
`restrictionEmbedding b m (B.leviEmbedding E γ)` equals
`(scaledBlockShape B d).leviEmbedding F (fun s => restrictionEmbedding b m_s γ_s)`. The
restriction of scalars indexes the coordinates of `F^{md}` by `finProdFinEquiv (i, k)`, the
`k`-th `F`-coordinate of the `i`-th coordinate of `E^m`. `scaledBlockShape_index_finProd` shows
that the `(a, k)` coordinate of block `s` of `scaledBlockShape B d` is the `k`-th `F`-coordinate
of the `a`-th coordinate of block `s` of `B`, and `restrictionEmbedding_finProd` reads off the
entries of the restriction of scalars in these coordinates. The two matrices are compared entry by
entry: inside a block both entries are the same entry of `leftMulMatrix b (γ_s)_{a c}`, and off the
blocks both are zero.

## The positive factor

`inductionTransferFactorOne_leviEmbedding` proves

`Δ^1(γ) · |N_{E/F} D_{H/M_H}(γ)|_F^{1/2} = ∏_s Δ^1(γ_s) · |D_{G/M_G}(γ)|_F^{1/2}`,

where `Δ^1(g) = |D_G(ι g)|_F^{1/2} / |N_{E/F} D_H(g)|_F^{1/2}` is `inductionTransferFactorOne`.
The Library's `weylDiscriminant_leviEmbedding` (a block diagonal element with regular semisimple
blocks has Weyl discriminant `∏_s D(γ_s) · D_{rel}`) is applied twice:

- in `GL_m(E)` to `γ`, giving `D_H(γ) = ∏_s D_{H_s}(γ_s) · D_{H/M_H}(γ)`;
- in `GL_{md}(F)` to the image of `γ`, rewritten by `restrictionEmbedding_leviEmbedding_eq`,
  giving `D_G(ι γ) = ∏_s D_{G_s}(ι γ_s) · D_{G/M_G}(γ)`.

The norm `N_{E/F}`, the absolute value and the square root are multiplicative on these
nonnegative products, and `|N_{E/F} D_{H/M_H}(γ)|_F^{1/2}` is nonzero because
`relativeParabolicDiscriminant_ne_zero` applies to the regular semisimple
`B.leviEmbedding E γ`; cancelling it gives the identity.

## The factor `κ(e₀ Δ̃(γ))`

*Resultants of the blocks* (section `Resultant`). The characteristic polynomial of
`σ^i (B.leviEmbedding E γ)` is `∏_s σ^i P_s` (`charpoly_entrywiseAut_leviEmbedding`, from the
Library's `charpoly_entrywiseAut` and `charpoly_leviEmbedding`). Since the `σ^i P_s` are monic,
Mathlib's `resultant_prod_left` and `resultant_prod_right` give
(`cyclicResultantProduct_leviEmbedding`)

`Δ̃(γ) = ∏_{i<j} ∏_{s,t} r(s, t, i, j)`, and `Δ̃(γ_s) = ∏_{i<j} r(s, s, i, j)`
(`cyclicResultantProduct_block`).

The product over pairs of blocks is split (`prod_prod_eq_diag_mul_pairs`) into the diagonal
`s = t`, which gives `∏_s Δ̃(γ_s)`, and the cross terms `r(s, t, i, j) r(t, s, i, j)` for `s < t`.
For a fixed pair `s < t`:

- `blockResultant_swap` (Mathlib's `resultant_comm`, the polynomials having degrees `m_s` and
  `m_t`): `r(t, s, i, j) = (-1)^{m_s m_t} r(s, t, j, i)`. Hence (`cross_mul_diag`)
  `∏_{i<j} r(s,t,i,j) r(t,s,i,j) · ∏_i r(s,t,i,i) = (-1)^{m_s m_t · d(d-1)/2} ∏_{i,j} r(s,t,i,j)`,
  the number of pairs `i < j` in `Fin d` being `d(d-1)/2` (`sum_card_Ioi`).
- `prod_blockResultant_diag`: `r(s, t, i, i) = σ^i Res(P_s, P_t)` (Mathlib's
  `resultant_map_map`), so `∏_i r(s,t,i,i) = N_{E/F} Res(P_s, P_t)` by
  `Langlands.BaseChange.prod_pow_apply_eq_norm`.
- `prod_prod_blockResultant`: `Q_t = ∏_j σ^j P_t` is the characteristic polynomial of
  `restrictionMatrixAlgHom b m_t γ_t` mapped to `E` (the Library's
  `charpoly_restrictionMatrixAlgHom_eq_prod` with `cyclicPowers_injective`), so it is fixed by
  every `σ^i` (`map_prod_conjCharpoly`). Then
  `∏_j r(s,t,i,j) = Res(σ^i P_s, Q_t) = σ^i Res(P_s, Q_t)`, and
  `∏_{i,j} r(s,t,i,j) = N_{E/F} Res(P_s, Q_t)`.

If `Res(P_s, P_t) ≠ 0` for `s ≠ t`, dividing gives
(`cyclicResultantProduct_leviEmbedding_eq`)

`Δ̃(γ) = ∏_s Δ̃(γ_s) · (-1)^{(Σ_{s<t} m_s m_t) d(d-1)/2} · N_{E/F}(z)`,
`z = ∏_{s<t} Res(P_s, Q_t) / Res(P_s, P_t)`.

The hypothesis holds by `resultant_charpoly_ne_zero`: `P_s P_t` divides the separable
characteristic polynomial of the regular semisimple `B.leviEmbedding E γ`, so `P_s` and `P_t` are
coprime and Mathlib's `resultant_ne_zero` applies.

*The comparison* (`inductionTransferFactorTwo_leviEmbedding`). `Δ̃(γ)` is nonzero by the Library's
`cyclicResultantProduct_ne_zero_of_regular_restriction`, so `N_{E/F}(z) ≠ 0` and `z ≠ 0`. Since
`N_{E/F}(z)` lies in the norm subgroup, which is the kernel of `κ`, `κ(N_{E/F} z) = 1`. For each
block, `e_s Δ̃(γ_s) = u_s` for some `u_s ∈ F^×`, by Galois descent
(`AuxiliaryTransfer.exists_algebraMap_eq_mul_cyclicResultantProduct`, Henniart–Herb 3.2) from
`e_s ≠ 0`, `σ e_s = (-1)^{m_s(d-1)} e_s` and `Δ̃(γ_s) ≠ 0`, the last again by
`cyclicResultantProduct_ne_zero_of_regular_restriction` at the regular semisimple
`restrictionEmbedding b m_s γ_s`. With `e₀ = h ∏_s e_s` and
`inductionBlockSign F B d = ε = (-1)^{(Σ_{s<t} m_s m_t) d(d-1)/2}`,

`e₀ Δ̃(γ) = h · ε · N_{E/F}(z) · ∏_s u_s`

in `F^×`. The Library's `inductionTransferFactorTwo_eq_of_algebraMap` evaluates both sides:
`κ(e₀ Δ̃(γ)) = κ(h ε) · ∏_s κ(e_s Δ̃(γ_s))`.

## Assembly

`cyclicInductionLeviTransferFactor` unfolds `inductionTransferFactor` as the product of the two
factors, substitutes the comparison of the second factors, and multiplies the comparison of the
positive factors, cast to `ℂ`, by `κ(h ε) ∏_s Δ^2(γ_s)` (`linear_combination`).
