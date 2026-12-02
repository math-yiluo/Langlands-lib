# Assembling a `ζ · y` factorization from pole data

This module proves the bookkeeping step at the end of Waldspurger's proof of Proposition
VI.4.1(ii) (J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), printed pp. 312–313, PDF pp. 78–79).
The source is registered as `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.
[DOI 10.1017/S1474748003000082](https://doi.org/10.1017/S1474748003000082)

Waldspurger writes each term `Y_s(χ_λ, ε)` of
the regularized inner integral as `ζ(λ, ε) y(λ, ε)`. Here `y` is continuous near `(0, 0)` and

`ζ(λ, ε) = Π_α ⟨λ, α̌⟩^{n(α)/2} ⟨λ + 2ε s⁻¹ρ, α̌⟩^{-n(α)/2}`.

He bounds `|ζ| ≤ 1` and obtains `ζ → 1` off finitely many hyperplanes. The module proves the
resulting finite-product and continuity argument for functions on a topological space with
a measure.

## Statement

`exists_zeta_factorization_of_poleData` takes a set `N₀`, a real `ε₀ > 0`, functions
`Y, Φ_s : X → ℝ → ℂ` (`s` in a finite type `ι`) and `L, dens : X → ℂ`. The pole data comprise the
following functions and conditions.

- root factors `ℓ_a : X → ℂ` and shifted root factors `f_{s,a} : X → ℝ → ℂ`, indexed by a
  finite type of roots `a`, with exponents `e_a`. Each `f_{s,a}` is continuous on
  `N₀ × [0, ε₀[`, `f_{s,a}(ω, 0) = ℓ_a(ω)` on `N₀`, and `‖ℓ_a(ω)‖ ≤ B ‖f_{s,a}(ω, ε)‖` for
  `ω ∈ N₀`, `0 < ε < ε₀`.
- a function `h` continuous on `N₀` and functions `g_s` continuous on `N₀ × [0, ε₀[`.

At almost every `ω ∈ N₀`, every `ℓ_a(ω)` is nonzero and the density factors as
`dens(ω) = h(ω) Π_a ℓ_a(ω)^{2 e_a}`. For `0 < ε < ε₀` the cleared terms are
`g_s(ω, ε) = Π_a (ℓ_a(ω) f_{s,a}(ω, ε))^{e_a} Φ_s(ω, ε)` and the expansion is
`Y(ω, ε) = Σ_s dens(ω) Φ_s(ω, ε)`. Finally `Σ_s dens(ω) Φ_s(ω, ε) → L(ω)` as `ε → 0⁺`.

The conclusion gives `ζ_k, y_k : X → ℝ → ℂ` indexed by `Fin (Fintype.card ι)` and a constant `c`.
For the same `N₀` and `ε₀`, these satisfy the five clauses of
`CommonLeviRegularizedWeakLocalFactorizationStatement`.

1. Each `y_k` is continuous on `N₀ × [0, ε₀[`.
2. `‖ζ_k(ω, ε)‖ ≤ c` for `ω ∈ N₀`, `0 < ε < ε₀`.
3. At almost every `ω ∈ N₀`, each `ζ_k(ω, ε) → 1` as `ε → 0⁺`.
4. At almost every `ω ∈ N₀`, `Y(ω, ε) = Σ_k ζ_k(ω, ε) y_k(ω, ε)` for `0 < ε < ε₀`.
5. At almost every `ω ∈ N₀`, `Σ_k y_k(ω, 0) = L(ω)`.

In Waldspurger's chart `ω = ω₀ ⊗ χ_λ`, the root factors are `ℓ_a(ω) = ⟨λ, α̌⟩` and
`f_{s,a}(ω, ε) = ⟨λ + 2ε s⁻¹ρ, α̌⟩`, and `e_a = n(α)/2`. One can take `B = 1` there, since
`⟨λ, α̌⟩` is imaginary and `⟨2ε s⁻¹ρ, α̌⟩` is real. The hypothesis on `dens` is the
holomorphy of `[Π_α ⟨λ, α̌⟩^{-n(α)}] μ(ω_λ)` (p. 312), and the hypothesis on `g_s` is the
holomorphy of the `J` operators after multiplication by `Π_α ⟨λ, α̌⟩^{n(α)/2}` (p. 312). The
limit hypothesis is the limit (10) of p. 313, identified there through IV.3 (4) and
`μ = γ(G|M)² c(G|M)² j⁻¹`. The lemma also allows multiplicative root factors such as
`1 - z_α`, for which `B` depends on `ε₀`.

## Proof

The proof takes `ζ_s(ω, ε) = Π_a (ℓ_a(ω) / f_{s,a}(ω, ε))^{e_a}` and
`y_s(ω, ε) = h(ω) g_s(ω, ε)`.

- `y_s` is a product of functions continuous on `N₀ × [0, ε₀[`.
- Each ratio `ℓ_a / f_{s,a}` has norm at most `B' = max B 1`. When `f_{s,a}` is
  nonzero this is the hypothesis `‖ℓ_a‖ ≤ B ‖f_{s,a}‖`. When `f_{s,a} = 0`, the ratio is `0`
  by Lean's convention for division by zero. So `c = Π_a B'^{e_a}` bounds `‖ζ_s‖`.
- The lemma `tendsto_nhdsGT_of_continuousOn_prod_Ico` shows that a function
  continuous on `N₀ × [0, ε₀[` tends at `ω ∈ N₀` to its value at `ε = 0` as `ε → 0⁺`.
  Applied to `f_{s,a}`, it gives `f_{s,a}(ω, ε) → ℓ_a(ω)`. Where every `ℓ_a(ω)` is nonzero,
  each ratio then tends to `1`, and so does `ζ_s`.
- Take a point where all the almost-everywhere hypotheses hold and
  `0 < ε < ε₀`. Each `f_{s,a}(ω, ε)` is nonzero, because `ℓ_a(ω) ≠ 0` and
  `‖ℓ_a‖ ≤ B ‖f_{s,a}‖`. Hence
  `(ℓ_a / f_{s,a})^{e_a} (ℓ_a f_{s,a})^{e_a} = ℓ_a^{2 e_a}`, and
  `ζ_s y_s = h Π_a ℓ_a^{2 e_a} Φ_s = dens · Φ_s`. Summing over `s` gives the expansion of `Y`.
- At such a point `Σ_s ζ_s(ω, ε) y_s(ω, ε)` tends to
  `Σ_s y_s(ω, 0)` as `ε → 0⁺`. It also agrees, for `0 < ε < ε₀`, with
  `Σ_s dens(ω) Φ_s(ω, ε)`, which tends to `L(ω)`. Limits in `𝓝[>] 0` are unique, so
  `Σ_s y_s(ω, 0) = L(ω)`.

The equivalence `Fintype.equivFin ι` supplies the indexing by `Fin (Fintype.card ι)`.
`Equiv.sum_comp` transports both finite sums.
