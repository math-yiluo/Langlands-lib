# Abstract ingredients of the pairing of intertwining integrals on a root divisor

The module `Langlands.Covering.KazhdanPatterson.KPIntertwiningDivisorPairingAbstract`
(namespace `Langlands.KazhdanPatterson.DivisorPairing`) contains the parts of the proof of the
divisor pairing of Kazhdan and Patterson (1984, Section II.1, proof of Theorem II.1.3,
pp. 112–113) that do not involve the cover. The module
`Langlands.Covering.KazhdanPatterson.KPIntertwiningDivisorPairingReduction` applies them to
`KPIntertwiningDivisorPairingStatement`.

Notation. `r` is the rank, positive roots of `GL_r` are pairs `(p, q)` with `p < q`, and
`α = (i, j)` with `i < j` is fixed, with `s = (i j)` (`Equiv.swap i j`). For a permutation `u`,
`N(u) = {(p, q) : p < q, u q < u p}` is `Aubert.Support.inversions u`. Fix a natural number `n` (in the
application, the degree of the cover). For `ν ∈ ℂ^r` and a positive root `β = (p, q)`,
`z_β(ν) = n(ν_p - ν_q)`. The density statement and the singular-case and pairing theorems below
assume `n ≠ 0`; their Lean statements carry the hypothesis `hn : n ≠ 0`. It is needed: for
`n = 0` every `z_β` vanishes identically, so the root hyperplanes are empty or all of `ℂ^r`, and
the pairing can fail. Given functions `Λ_β`, `Λ'_β` on `ℂ`,

`P_u(ν) = ∏_{β ∈ N(u)} Λ_β(1 + z_β(ν))`,  `Q_u(ν) = ∏_{β ∈ N(u)} Λ'_β(1 - z_β(ν))`.

## Combinatorics

- `prod_eq_prod_cross`: a product over all pairs of a function that is `1` off the rows and
  columns of `i` and `j`, and at the four pairs of `{i, j}`, is the product over `k` of its values
  at `(i, k)`, `(j, k)`, `(k, i)` and `(k, j)`.
- `prod_inversions_erase_eq`: let `w j < w i` (that is, `α ∈ N(w)`). Let `R` be a function on
  pairs, with values in a commutative group, such that `R(s p, s q) = R(p, q)` for every positive
  root `(p, q) ≠ α` with `s p < s q`, and `R(i, k) R(k, j) = 1` for `i < k < j`. Then
  `∏_{N(w) ∖ {α}} R = ∏_{N(w s)} R`.

  Proof. Extend both products to all pairs by `1` and pull the second back along `s × s`. The
  quotient of the two is `1` off the rows and columns of `i` and `j`, so by
  `prod_eq_prod_cross` it is a product over `k` of four values. For each `k` this product is `1`:
  for `k < i` or `j < k` the two roots through `k` are exchanged by `s` and `R` agrees on them; for
  `i < k < j` a case analysis on the position of `w k` relative to `w j` and `w i` leaves either
  nothing or the factor `R(i, k) R(k, j) = 1`.
- `eta_swap`: let `η` be a function on pairs, with values in a commutative monoid, with
  `η(a, d) = η(a, b) η(b, d)` for `a < b < d` and `η(i, j) = 1`. Then `η(s p, s q) = η(p, q)` for
  every positive root `(p, q) ≠ α` with `s p < s q`. Proof: if `(p, q)` meets `{i, j}` in one
  point, say `p = i` and `j < q`, then `η(i, q) = η(i, j) η(j, q) = η(j, q)`; the cases `p = j`,
  `q = i`, `q = j` are the same; otherwise `s` fixes `p` and `q`.

## Analysis

- `eq_of_frequently_eq`, `eq_of_eventually_dense`: two functions continuous at `x` agree at `x`
  if they agree at points arbitrarily close to `x`, for instance near `x` on the intersection of
  an open dense set and a dense set.
- `dense_root_ne`: for `n ≠ 0`, the complement of a root hyperplane `z_α(ν) = z₀` is dense in
  `ℂ^r`. (For `n = 0` and `z₀ = 0` the complement is empty.)
- `eventually_analyticAt_comp`: if `g` is analytic at `φ(x)` and `φ` is continuous, then `g` is
  analytic at `φ(ν)` for every `ν` near `x`. This is a statement about `g` at the moving points
  `φ(ν)`; the composition `g ∘ φ` need not be analytic, as `φ` is only continuous.
- `continuousAt_prod_comp`: if `φ_p` is continuous and `Λ_p` is analytic at `φ_p(x)` for each `p`
  in a finite set `N`, then `ν ↦ ∏_{p ∈ N} Λ_p(φ_p(ν))` is continuous at `x`.
- `continuous_one_add_root`, `continuous_one_sub_root`: the maps `ν ↦ 1 + n(ν_i - ν_j)` and
  `ν ↦ 1 - n(ν_i - ν_j)` are continuous.
- `prod_mul_eq_of_regular` (**regular case**): let `D` be open dense and `S` open, and let
  `P(ν) M(ν) = Q(ν) h(ν)` hold on `D ∩ S` at the points where the factors of `P` and `Q` are
  analytic (`P`, `Q` the products over a finite set of roots). If these factors are analytic at
  `x ∈ S`, `h` is continuous at `x` and `M = c` near `x` on `D` with `c` continuous at `x`, then
  `P(x) c(x) = Q(x) h(x)`. Both sides are continuous at `x`, and they agree near `x` on `D`.
- `prod_erase_mul_eq_neg_of_residue` (**singular case**): let `n ≠ 0`, suppose `α ∈ N` and, in
  the transverse variable `δ`, `δ Λ_α(1 + z₀ + δ) = A(δ)` and `δ Λ'_α(1 - z₀ - δ) = B(δ)` for small `δ ≠ 0`,
  with `A`, `B` analytic at `0` and `B(0) = -A(0) ≠ 0`. Let `x ∈ S` satisfy `z_α(x) = z₀`, with
  the factors of the other roots of `N` analytic at `x`. Then the identity `P M = Q h` of the
  regular case gives `P̃(x) c(x) = -Q̃(x) h(x)`, where `P̃`, `Q̃` are the products over
  `N ∖ {α}`. Proof: at points `ν` near `x` with `δ = z_α(ν) - z₀ ≠ 0`, multiplying the identity by
  `δ` turns the factors of `α` into `A(δ)` and `B(δ)`. The resulting identity
  `A(δ) P̃ M = B(δ) Q̃ h` extends to `x` by `eq_of_eventually_dense`, where `A(0)`, `B(0) = -A(0)`
  and `A(0) ≠ 0` give the claim.
- `prod_ratio_cross` (**ratios of normalizing factors**): write `L_β = Λ_β(1 + z_β(x))` and
  `L'_β = Λ'_β(1 - z_β(x))`, all nonzero for `β ≠ α`. Suppose `L_{sβ} = L_β` and
  `L'_{sβ} = L'_β` whenever `s` keeps `β` positive, and `L'_{ik} = L_{kj}`, `L'_{kj} = L_{ik}` for
  `i < k < j`. If `α ∈ N(w)`, then `∏_{N(w)∖{α}} L' · ∏_{N(ws)} L = ∏_{N(w)∖{α}} L · ∏_{N(ws)} L'`.
  This is `prod_inversions_erase_eq` for `R = L'/L` in the group of units of `ℂ`; the second
  pair of relations gives `R(i, k) R(k, j) = 1`.
- `pairing_at_good_point`: let `n ≠ 0`. At a point `x ∈ S` with `z_α(x) = z₀` where the factors
  of all positive roots other than `α` are analytic and nonzero, the identities `P_w M₁ = Q_w h₁` and
  `P_{ws} M₂ = Q_{ws} h₂`, the residue datum of `α`, the ratio relations at `x` and
  `H₁(x) h₁(x) = H₂(x) h₂(x)` give `H₁(x) c₁(x) + H₂(x) c₂(x) = 0`. Proof: the singular case
  for `w` (as `α ∈ N(w)`) gives `P̃_w c₁ = -Q̃_w h₁`; the regular case for `w s` (as `α ∉ N(ws)`)
  gives `P_{ws} c₂ = Q_{ws} h₂`; with `prod_ratio_cross` and the nonvanishing of the factors,
  `H₁ c₁ = -(Q̃_w / P̃_w) H₁ h₁ = -(Q_{ws} / P_{ws}) H₂ h₂ = -H₂ c₂`.
- `divisor_pairing_core` (**the pairing, abstract form**): let `n ≠ 0`, let `α ∈ N(w)`, let
  each `Λ_β`, `Λ'_β` be meromorphic on `ℂ` and not identically zero near any point, let `S` be open with
  `ν₁ ∈ S`, put `z₀ = z_α(ν₁)`, and suppose:
  - `P_w M₁ = Q_w h₁` on `D₁ ∩ S` and `P_{ws} M₂ = Q_{ws} h₂` on `D₂ ∩ S`, wherever the factors
    are analytic, with `D₁`, `D₂` open dense and `h₁`, `h₂` continuous on `S`;
  - `H₁ h₁ = H₂ h₂` on `S ∩ {z_α = z₀}`, with `H₁`, `H₂` continuous;
  - the residue datum of `α` at `z₀`;
  - the ratio relations of `prod_ratio_cross` at every point of `{z_α = z₀}`, wherever the
    values involved are analytic;
  - `M₁ = c₁` near `ν₁` on `D₁` and `M₂ = c₂` near `ν₁` on `D₂`, with `c₁`, `c₂` analytic at
    `ν₁`.

  Then `H₁(ν₁) c₁(ν₁) + H₂(ν₁) c₂(ν₁) = 0`.

  Proof. Move along the line `ν₁ + t v` with `v = NormalizedConstantTerm.divisorDirection α`,
  which stays in the hyperplane `z_α = z₀` and is transverse to the hyperplanes of the other
  roots. For small `t ≠ 0` the point lies in `S`, `c₁`, `c₂` are analytic there and the
  agreements `M_k = c_k` hold near it, and the factors of all roots other than `α` are analytic
  and nonzero there (`NormalizedConstantTerm.eventually_root_line`, for meromorphic functions
  not identically zero near any point, with `NormalizedConstantTerm.divisorDirection_sub_ne_zero`
  for the transversality). At these points `pairing_at_good_point` applies, and continuity of
  `H₁ c₁ + H₂ c₂` at `ν₁` gives the value `0` at `t = 0`.

## Relation to the literature

Kazhdan and Patterson (pp. 112–113) multiply the Eisenstein series by the product of the
L-functions of the positive roots and write the constant term of the result as a sum over
`w ∈ W`. The summand of `w` is a product of completed L-functions times the normalized
intertwining operator of `w` (the normalization of p. 112). The polar terms are these summands.
For a simple root `α` they consider the summands of `w` and `w s_α` at a point with
`ω_α^n = 1` where no other root is singular. There the two L-products differ by exactly one
factor, which has a pole, and the residues of the two summands are negatives of each other. The
normalized operators of `w` and `w s_α` agree at such points (by a comparison of models), so the
residues cancel.

This module reduces the cancellation to three facts:

- the simple pole of the factor of `α`, with opposite residues for `Λ_α` and `Λ'_α`
  (`B(0) = -A(0)`);
- the matching of the remaining factors: invariance under `s` and the relations between the
  factors of `(i, k)` and `(k, j)` (`prod_ratio_cross`);
- the equality of the normalized operator coefficients on the divisor, which is the hypothesis
  `H₁ h₁ = H₂ h₂`. This equality is what cancels the residues.

The module works at a generic point of the divisor and extends to every point by continuity, so
it covers every positive root `α`, not only simple ones.

## References

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  Section II.1, Theorem II.1.3 and its proof (pp. 111–113).
