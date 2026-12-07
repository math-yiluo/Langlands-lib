# Holomorphy of a normalized Weyl sum

The module `Langlands.Covering.KazhdanPatterson.KPNormalizedConstantTermAbstract` proves the
function-theoretic part of the holomorphy of the normalized constant term of the
Kazhdan–Patterson Eisenstein series (`KPNormalizedConstantTermHolomorphyStatement`), for abstract
data. The module
`Langlands.Covering.KazhdanPatterson.KPNormalizedConstantTermReduction` applies it to the Eisenstein
series. All declarations are in the namespace `Langlands.KazhdanPatterson.NormalizedConstantTerm`.
The argument follows the proof of the last assertion of Theorem II.1.3 of Kazhdan and Patterson
(*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), pp. 112–113): the terms of the normalized constant
term have at most simple poles along the hyperplanes `ω_α^n = 1`, and the residues of the terms for
`w` and `w s_α` cancel. Unlike the source it treats every positive root `α` with trivial root
character at the point directly, so it needs no reduction to simple roots.

## Notation

`posRoots r` is the set of pairs `p = (i, j)` with `i < j` in `Fin r`, the positive roots of
`GL_r` (`mem_posRoots`). For `ν ∈ ℂʳ` write `z_p(ν) = n(νᵢ - νⱼ)` and, for a fixed `ν₀`,
`L_p(ν) = n((νᵢ - νⱼ) - (ν₀ᵢ - ν₀ⱼ)) = z_p(ν) - z_p(ν₀)`.

## Helper results

- `dense_good`, `isOpen_good`: for meromorphic functions `Λ_p` on `ℂ` that are not identically
  zero near any point, the set of `ν` at which every `Λ_p` (`p ∈ posRoots r`) is analytic at
  `z_p(ν)` and `1 + z_p(ν)`, and `L_p(ν) ≠ 0` for `p` in a given subset `S`, is dense and open.
  Density is proved along the line through any point in the direction `genericDirection r`.
- `divisorDirection p`: the vector `k ↦ k` with the entry at `j` replaced by `i`, for `p = (i, j)`.
  It is tangent to the hyperplanes `νᵢ - νⱼ = const` (`divisorDirection_sub_self`), and every
  other root expression is nonconstant along it (`divisorDirection_sub_ne_zero`).
- `sum_eq_zero_of_add_mul_swap`: a sum over the permutations whose terms for `w` and `w s` are
  opposite vanishes (reindex by `w ↦ w s`).
- `analyticAt_root`, `analyticAt_root'`: the maps `ν ↦ c + z_p(ν)` and `z_p` are analytic.
- `prod_mul_prod_mul_eq`, `prod_sdiff_mul_prod_mul_eq`, `eq_div_mul_of_prod`: the finite product
  identities used to normalize one term, stated for functions on a finite index type.

## The main result

`exists_differentiableOn_normalizedWeylSum` has the following hypotheses, for `n ≠ 0`, `ν₀ ∈ ℂʳ`
and an open set `W ⊆ ℂʳ`:

1. *(L-functions)* `Λ_p` is meromorphic on `ℂ` and not identically zero near any point, for
   `p ∈ posRoots r`. A predicate `act p` marks the active roots; let `e_p = 1` if `act p` and
   `e_p = 0` otherwise. There are functions `c1 p`, `c0 p` analytic at `1 + z_p(ν)` and `z_p(ν)`
   for `ν ∈ W` with `L_p(ν)^{e_p} Λ_p(1 + z_p(ν)) = c1 p (1 + z_p(ν))` and
   `L_p(ν)^{e_p} Λ_p(z_p(ν)) = c0 p (z_p(ν))` wherever `Λ_p` is analytic there, and
   `c1 p (1 + z_p(ν₀)) ≠ 0` for active `p`. For inactive `p`, the two analytic compositions
   are holomorphic representatives that agree with the corresponding supplied values at the
   points of analyticity. For active `p`, division by `L_p` gives representatives with at
   most a simple pole along `L_p = 0`. The shifted representative has nonzero coefficient of
   `1/L_p` at `ν₀`.
2. *(Continued operators)* `M_w` (`w` a permutation) are continuous on an open dense set `DM`.
   For sets `N w ⊆ posRoots r` and functions `hw_w` holomorphic on `W`,
   `(∏_{q ∈ N w} Λ_q(1 + z_q)) M_w = (∏_{q ∈ N w} Λ_q(z_q)) hw_w` on `W ∩ DM`, where the
   `Λ_q` are analytic.
3. *(Heights)* `ht_w` are entire.
4. *(Pairing)* For an active root `p`, a permutation `w`, a point `ν'` of `W` with
   `L_p(ν') = 0`, and functions `c₁`, `c₂` analytic at `ν'` that agree near `ν'` on `DM` with
   `M_w` and `M_{w s}`, `s = Equiv.swap i j`:
   `ht_w(ν') c₁(ν') + ht_{w s}(ν') c₂(ν') = 0`.
5. *(Constant term)* `CT` is continuous on an open set `U` and equals `∑_w ht_w M_w` on `U ∩ DM`.

The conclusion: there is `h` holomorphic on `W` with
`(∏_{p ∈ posRoots r} Λ_p(1 + z_p(ν))) CT(ν) = h(ν)` at every `ν ∈ W ∩ U` at which every
`Λ_p` is analytic at `1 + z_p(ν)`.

## Proof

Write `E1_p(ν) = c1 p (1 + z_p(ν))`, `E0_p(ν) = c0 p (z_p(ν))`, holomorphic on `W`, and
`F = ∑_w (∏_{q ∈ R \ N w} E1_q)(∏_{q ∈ N w} E0_q) hw_w ht_w`, with `R = posRoots r`, holomorphic on
`W`. Let `S` be the set of active roots.

1. *Normalization of the terms.* On `W ∩ U ∩ DM`, where all `Λ_p` are analytic at `z_p` and
   `1 + z_p`, `(∏_{p ∈ S} L_p)(∏_p Λ_p(1 + z_p)) CT = F`. Splitting the products over `R` into
   `R \ N w` and `N w`, each term becomes `∏_{R \ N w} E1 · ∏_{N w} E0 · hw_w · ht_w`
   (`prod_mul_prod_mul_eq`).
2. *Generic points of a divisor.* Let `p` be active and `ν'` a point of `W` on `L_p = 0` at which
   `E1_q(ν') ≠ 0` for every `q`. Near `ν'`, `M_w` agrees on `DM` with
   `ext_w = (∏_{N w} E0 / ∏_{N w} E1) hw_w`, which is analytic at `ν'`: the two agree on the dense
   set where all `Λ_q` are analytic (`eq_div_mul_of_prod`), and both are continuous on `DM` near
   `ν'` (`Set.EqOn.of_subset_closure`). Each term of `F` at `ν'` is `(∏_R E1)(ν') ht_w(ν') ext_w(ν')`
   (`prod_sdiff_mul_prod_mul_eq`), and the pairing hypothesis with `c₁ = ext_w`,
   `c₂ = ext_{w s}` makes the sum vanish (`sum_eq_zero_of_add_mul_swap`). So `F(ν') = 0`.
3. *Vanishing on the divisors.* For a point `ν₁ ∈ W` on `L_p = 0`, the points
   `ν₁ + t · divisorDirection p` stay on `L_p = 0`, and for all small `t ≠ 0` they lie in `W`, the
   other `Λ_q` are analytic and nonzero at `1 + z_q` and the other root forms are nonzero there
   (`eventually_root_line`, `eventually_rootForm_ne_zero`). Then `E1_q ≠ 0` there for every `q`
   (for `q = p`, `E1_p` is constant along the divisor with the nonzero value
   `c1 p (1 + z_p(ν₀))`), so `F` vanishes by step 2, and by continuity `F(ν₁) = 0`
   (`eq_zero_of_eventually_line`).
4. *Division.* `F = (∏_{p ∈ S} L_p) h` with `h` holomorphic on `W`
   (`exists_differentiableOn_prod_mul_eq_of_vanishes_on_roots`).
5. *Comparison.* On the open set `O` of points of `W ∩ U` where every `Λ_p` is analytic at
   `1 + z_p`, both `(∏_p Λ_p(1 + z_p)) CT` and `h` are continuous. They agree on the intersection
   of `O` with `DM` and the dense open set of `dense_good` for `S`, by steps 1 and 4 and
   cancellation of `∏_{p ∈ S} L_p ≠ 0`. That intersection is dense in `O`, so they agree on `O`.

In step 2 the pairing cancels the height-weighted values of local analytic representatives
that agree with `M_w` and `M_{w s}` on `DM` near the point. The product `∏_R E1` is common to
all summands, so the cancellation applies for any `N w` and `N(w s)` satisfying the hypotheses.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142, proof of
Theorem II.1.3, printed pp. 112–113 (PDF pp. 79–80). The page of
`KPEisensteinHolomorphyStatement` records why their reduction to a simple active root does not hold
in the closed chamber; the argument here does not use it.
