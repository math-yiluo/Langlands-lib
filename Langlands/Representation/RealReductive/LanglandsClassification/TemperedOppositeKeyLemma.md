# Scalar integrals against `M`-translates of `K ∩ M`-finite vectors

The compact values `f = compactValue r` of `TemperedOppositeCompactValues` satisfy
`⟪w, f(k)⟫ = ∫ ⟪w, F_x(k n̄)⟫ dn̄` for `K ∩ M`-finite `w ∈ leviHC`. To evaluate the induced
function at a general `g = k z n̄` one needs this identity for `w = σ(m) z`, `m ∈ M`, `z`
`K ∩ M`-finite, which is in general not `K ∩ M`-finite. The main theorem is

- `scalarIntegral_action_eq`: `∫ ⟪σ(m) z, F_x(k n̄)⟫ dn̄ = ⟪σ(m) z, f(k)⟫`.

## Proof

Let `y = σ(m) z` and let the defect be `D_k(w) = ∫ ⟪w, F_x(k n̄)⟫ dn̄ - ⟪w, f(k)⟫`
(`defect`).

1. `defect_mul`: `D_{k c}(y) = D_k(σ(c) y)` for `c ∈ K ∩ M`, by the `Levi` identity
   `integral_inner_mul_zeroLevi` and covariance `compactValue_mul`.
2. `defectFun w a` is the continuous function `c ↦ ∑ᵢ (c⁻¹ · a)ᵢ δᵢ(w)` on `K ∩ M`, where
   `(·)ᵢ` are coordinates in the basis `bᵢ` of `orbitSpan x` and
   `δᵢ(w) = ∫ ⟪w, F_{bᵢ}(n̄)⟫ dn̄ - ⟪w, r(bᵢ)⟫` (`basisDefect`). It is linear in `a`, and its
   left translates are the functions `defectFun w (h · a)` (`defectFun_translate`), so they
   span a finite-dimensional space (`isLeftFinite_defectFun`). By `defect_eq_sum`,
   `φ(c) = D_{k c}(y)` is the value at `c` of `defectFun y (k⁻¹ · x)`
   (`defect_mul_eq_defectFun`).
3. The average `u = ∫_{K ∩ M} φ(c) σ(c) y dc` is therefore `K ∩ M`-finite
   (`Langlands.Analysis.CompactGroupAverage`) and lies in `leviHC`, so `D_k(u) = 0` by
   `inner_compactValue`.
4. Interchanging the integrals over `K ∩ M` and `N̄` (Fubini; `N̄` is closed in `G`
   (`isClosed_coverNbar`), so Haar measure on it is σ-finite (`sigmaFinite_coverNbar`), and
   `integral_norm_inner_action_zeroLevi` together with `integrable_inner_action` give
   absolute integrability) gives `D_k(u) = ∫ |φ(c)|² dc`.
5. Hence `φ = 0` on `K ∩ M` (continuity), and `D_k(y) = φ(1) = 0`.

## Origin

In Wallach, *Real Reductive Groups I* (1988), §5.3.1–5.3.3, printed pp. 144–146, the
intertwining integral is a vector-valued integral and its values are defined for all
vectors at once. Here only scalar integrals against `K ∩ M`-finite vectors converge by
the available estimates, and this lemma, proved by averaging over `K ∩ M`, extends the
scalar identity from `K ∩ M`-finite vectors to their `M`-translates.
