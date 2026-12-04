# The kernel of the Levi pairing of square-integrable forms near `ω = 0`

Module `Langlands.Global.AdelicLeviPairingSquareIntegrableKernel`, namespace
`Langlands.Global.ArthurTruncation`. The statements are internal.

## Purpose and sources

Lapid (*On Arthur's asymptotic inner product formula of truncated Eisenstein series*, 2011, §5.2,
p.320, and §7, p.324) uses, for a standard parabolic subgroup `Q` and automorphic forms `φ`, `ψ`
on `U_Q(𝔸) M_Q(F) \ G(𝔸)`, the `ω`-twisted Levi integral
`∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk`. Lapid's `I^{M_Q}` is a sum over the standard parabolic
subgroups `R ⊆ Q` of integrals over the norm-one quotient `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`. The Library
writes it in a weighted form (module `Langlands.Global.AdelicLeviRegularizedTruncatedInnerProduct`):
the sum over `R ⊆ Q` of the integrals over `K × (R ∩ M_Q)(F) \ M_Q(𝔸)` of

`β(y(m)) · m^λ · Λ^{T,R}φ(m k) · conj(Λ^{T,R}ψ(m k)) · e^{⟨ω, H_R(m) − H_Q(m)⟩} · τ_R^Q(H_0(m) − T)`

(`leviTwistedPairingIntegrand`; the last four factors are `leviPairingKernel` at `(m, k)`), with a
continuous compactly supported weight `β` of the coordinates `y(m)` of `H_Q(m)`. For `∫ β = 1` and
`λ = −(x + x̄')`, where `x`, `x'` are the `A_Q`-central exponents of `φ`, `ψ`, integrating out the
split component `A_Q` gives Lapid's norm-one integral back. The section on the correspondence with
the source in that module explains this. When `φ` and `ψ` are square-integrable, Lapid states that
the integral converges for `ω` near `0` (§5.2, p.320) and gives no proof. The convergence rests on
the exponents of the constant terms along `R`. Lapid normalizes exponents by the half modulus (§2,
(1), p.311), so an exponent of the ordinary action of the split component `A_R` is
`λ_k = μ_k + ρ_R` with a normalized exponent `μ_k`. For the square-integrable inducing forms of
`A²_Q`, `Re μ_k = ∑_{β ∈ Δ_R^Q} d_{kβ} β` with all `d_{kβ} < 0`: the necessity direction of
Mœglin–Waldspurger, *Spectral decomposition and Eisenstein series*, 1995, I.4.11, p.74, stated
there for forms with a unitary central character that are square-integrable modulo the centre,
as Lapid applies it to the forms of `A²_P` in the proof of Lemma 6 (2011, §6, p.322). The
ordinary exponents `λ_k` need not have negative real parts. This module proves the convergence of
each term `R ⊊ Q`, and the integrability of the term `R = Q` for every `ω`. The module
`Langlands.Global.AdelicLeviTwistedPairingSquareIntegrableConvergenceProof` assembles them.

The module `Langlands.Global.AdelicLeviTwistedPairingConvergence` proves convergence for arbitrary
automorphic forms when `Re ⟨ω, α^∨⟩` is very negative. Its estimate of `Λ^{T,R}φ` loses a factor
`e^{r ‖H‖}` in every direction, which is too much near `ω = 0`. The proof here follows the same
plan and replaces that estimate, in the direction of the split component `A_R^Q` of `R ∩ M_Q`, by
the exact behaviour of `Λ^{T,R}φ` under the positive split component `A_R`. It was written for
this module and is not taken from a source.

Throughout, `𝓕` is the canonical standard parabolic family
`StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν`, `R ⊆ Q` are the standard parabolic
subgroups with `Δ_0^R = SR ⊆ SQ = Δ_0^Q`, `K` is a subgroup of `G(𝔸)` with `P_0(𝔸) K = G(𝔸)`, and
the decay hypothesis `hLG` is the conclusion of
`relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay` at the truncation parameter `T`:
for every automorphic `φ'` on `U_R(𝔸) M_R(F) \ G(𝔸)`, `Λ^{T,R}φ'` has the bounds at translates of
positive torus points stated there.

## The idea

Let `R ⊊ Q` and `φ ∈ 𝒜²_Q`. Then `Λ^{T,R}φ = Λ^{T,R}φ_R`, and the constant term is a finite sum
`φ_R = ∑_k f_k` with `f_k(a g) = a^{λ_k} p_{k,g}(H_R(a))` for `a` in the positive split component
`A_R`, where `λ_k = μ_k + ρ_R` and `Re μ_k = ∑_β d_{kβ} β` on `𝔞_R` with `d_{kβ} < 0`, `β` running
over the simple roots of `M_Q` outside `M_R`. The truncation `Λ^{T,R}` commutes with left
translation by `A_R`, so every orbit `a ↦ Λ^{T,R}φ(a z)` lies in the finite-dimensional space
`𝒫` of the functions `a ↦ ∑_k a^{λ_k} p_k(H_R(a))`, `deg p_k ≤ n`
(`relativeTruncation_mem_splitOrbitSpace`). Point evaluations interpolate in `𝒫`:

`Λ^{T,R}φ(a z) = ∑_j Λ^{T,R}φ(a_j z) ℓ_j(a)` with fixed `a_j ∈ A_R`, `ℓ_j ∈ 𝒫`.

At a chart point `m = n b x y κ` of `(R ∩ M_Q)(F) \ M_Q(𝔸)¹` (see the module
`Langlands.Global.AdelicLeviPairingChartEstimates`) the point `b ∈ A_R^Q` is the image of a point
`x_b ∈ A_R`, so `Λ^{T,R}φ(m g)` is a combination of the values `ℓ_j(x_b)` with coefficients
`Λ^{T,R}φ(a_j · x y κ g)` that no longer involve `b`; these are bounded by the rapid decay of
`Λ^{T,R}φ` in the direction of `M_R`. The functions `ℓ_j(x_b)` are bounded by
`|x_b^{ρ_R}| e^{∑_β D_β β(H(b))}` times a polynomial, `D_β < 0`, on the chamber
`β(H(b)) ≥ −M`, which contains the chart points where `τ_R^Q` is nonzero
(`exists_chart_cutoff_exponent_le`). The two factors `|x_b^{ρ_R}|` (one for `φ`, one for `ψ`) cancel
the modular density `δ_{R ∩ M_Q}(b)^{-1}` of the coordinates, and
`∫_{A_R^Q} e^{∑_β (D_β + D'_β) β(H(b)) + Re ⟨ω', H(b)⟩} (1 + ‖H(b)‖)^N db` over the chamber is
finite when `ω' = ω ∘ (1 − (·)_Q)` is small on `𝔞_R^Q`.

## Results

* `exists_interpolation_relativeTruncation_of_squareIntegrable`. Let `K` be maximal compact,
  `R ⊊ Q` and `φ ∈ 𝒜²_Q` (`IsSquareIntegrableInducedForm`). There are natural numbers `m`, `n`,
  points `a_1, …, a_m ∈ A_R`, functions `ℓ_1, …, ℓ_m` on `A_R`, real numbers `D_β < 0` indexed by
  the simple roots `β` of `M_Q` outside `M_R`, and constants `G(M) ≥ 0` such that

  1. `Λ^{T,R}φ(a z) = ∑_j Λ^{T,R}φ(a_j z) ℓ_j(a)` for all `a ∈ A_R`, `z ∈ G(𝔸)`;
  2. `∑_j |ℓ_j(x_b)| ≤ |x_b^{ρ_R}| (1 + ∑_α |y_α(b)|)^n e^{∑_β D_β t_β(b)} G(M)` for every point
     `b` of the relative positive split component of `R ∩ M_Q` with root coordinates
     `t_β(b) ≥ −M` and every `x_b ∈ A_R` with the same image in `G(𝔸)` as a positive torus point
     whose logarithm is the functional of the relative split vector of `b`.

  Proof: `StandardParabolicFamily.exists_polynomialOrbits_constantTerm_of_squareIntegrable`
  gives the decomposition of `φ_R`; `relativeTruncation_mem_splitOrbitSpace` puts the orbits in
  `StandardParabolicFamily.splitOrbitSpace`, which is finite-dimensional
  (`finiteDimensional_splitOrbitSpace`); `Langlands.Analysis.exists_interpolation` gives 1, and
  `StandardParabolicFamily.exists_sum_norm_le_of_mem_splitOrbitSpace` gives 2.

* `exists_lintegral_leviPairingKernel_le_of_interpolation`. Let `φ`, `ψ` be automorphic on
  `U_Q(𝔸) M_Q(F) \ G(𝔸)`, with the decay hypothesis `hLG`, and suppose that `Λ^{T,R}φ` and
  `Λ^{T,R}ψ` have interpolation data as in 1 and 2 above (with exponents `D_β`, `D'_β` and degrees
  `n₁`, `n₂`). For a compact set `Ω_g ⊆ G(𝔸)` there is `ε > 0` such that for every `ω` with
  `|Re ⟨ω, α̌_R − (α̌_R)_Q⟩| ≤ ε` for the projected coroots `α̌_R` of the simple roots `α` of `M_Q`
  outside `M_R`, the integrals over the chosen fundamental domain of `(R ∩ M_Q)(F)` in `M_Q(𝔸)¹`
  of the absolute value of the kernel at `(m, g)` are bounded uniformly for `g ∈ Ω_g`.

  Proof. By `StandardParabolicFamily.exists_parabolicQuotient_lintegral_le` it is enough to
  bound the kernel at the chart points `m = n b x y κ` by `Φ(b) δ(x) σ(x)^{-d}` with
  `∫ δ_{R ∩ M_Q}(b)^{-1} Φ(b) db < ∞`, where `δ` is the modulus of the Siegel torus of `M_R`. For
  every `b` choose `x_b ∈ A_R` and a torus point by
  `StandardParabolicFamily.exists_positiveSplitComponent_relativeSplitPoint`. The theorem
  `exists_norm_chart_le_of_interpolation` bounds `|Λ^{T,R}φ(m g)|` by
  `B₁ Θ₁(b) e^{r₁ σ(x)} e^{−n ∑_β log |β(x)|}` and `|Λ^{T,R}ψ(m g)|` by `B₂ Θ₂(b) e^{r₂ σ(x)}`,
  with `Θ₁(b) = ∑_j |ℓ_j(x_b)|`, `Θ₂(b) = ∑_j |ℓ'_j(x_b)|`; `exists_chart_cutoff_exponent_le`
  bounds the exponential factor and `τ_R^Q` by `[t_β(b) ≥ −M] e^E e^{∑_α s_α y_α(b)}`; and
  `e^{(r₁ + r₂) σ(x) − n ∑_β log |β(x)|} ≤ C δ(x) σ(x)^{-d}` on the chamber for suitable `n`
  (`exists_leviChamber_exp_le`). So one can take
  `Φ(b) = B₁ B₂ C · [t_β(b) ≥ −M] e^E e^{∑_α s_α y_α(b)} · Θ₁(b) Θ₂(b)`
  (`chart_product_le_of_interpolation`). By 2 and the identity
  `|x_b^{ρ_R}|² δ_{R ∩ M_Q}(b)^{-1} = 1`,
  `δ_{R ∩ M_Q}(b)^{-1} Φ(b) ≤ A · [t_β(b) ≥ −M] e^{∑_β (D_β + D'_β) t_β(b) + ∑_α s_α y_α(b)}
  (1 + ∑_α |y_α(b)|)^{n₁ + n₂}` (`density_mul_chart_le`), and the integral of the right side is
  finite for `|s_α| ≤ ε` by `StandardParabolicFamily.lintegral_relativePositive_chamber_lt_top`.

* `exists_integrable_leviPairing_family_of_squareIntegrable`. Let `K` be maximal compact,
  `R ⊊ Q`, `φ`, `ψ ∈ 𝒜²_Q`, with `hLG`. Let `Γ` be a discrete subgroup of `M_Q(F)` whose image in
  `G(𝔸)` lies in `R(F)` and which contains the rational points of `R ∩ M_Q`, `μ_M` a Haar measure
  on `M_Q(𝔸)`, `β` a continuous compactly supported weight and `λ` a parameter. There is `ε > 0`
  such that for every `ω` with `|Re ⟨ω, α̌_R − (α̌_R)_Q⟩| ≤ ε` for all `α` as above, the function
  `(k, m) ↦ β(y(m)) m^λ ·` (kernel at `(m, k)`) is integrable on `K × Γ \ M_Q(𝔸)`.

  Proof: as for `exists_integrable_leviPairing_family`. In the coordinates `m = b n`
  (`b ∈ A_Q`, `n ∈ M_Q(𝔸)¹`) the integrand is `β(y(b)) b^λ` times the kernel at `(n, b k)`
  (`leviPairingKernel_positivePointMap_mul`); `b` stays in a compact set, on which the integral
  over `n` is bounded by the previous theorem, and
  `InducedInnerProductIntegrable.integrable_weightedKernel` applies.

* `exists_integrable_leviPairing_of_squareIntegrable`. The same for the standard Levi component
  and parabolic subgroup of a set `J` of characters equal to the index set of `Q` in the canonical
  family, and `Γ = (R ∩ M_Q)(F)` (`leviParabolicRationalSubgroup`): there are `ε > 0` and a finite
  set `S_v ⊆ 𝔞_0` such that the function is integrable for every `ω` with `|Re ⟨ω, v⟩| ≤ ε` for all
  `v ∈ S_v`. The set `S_v` consists of the vectors `α̌_R − (α̌_R)_Q`.

* `integrable_leviPairing_self_of_eq`. For `R = Q`, automorphic `φ`, `ψ` on
  `U_Q(𝔸) M_Q(F) \ G(𝔸)` and `hLG` for `R = Q`, the function is integrable for every `ω`: the
  exponential factor is `e^{⟨ω, H_Q(m) − H_Q(m)⟩} = 1`, so the function does not depend on `ω`,
  and it is integrable for `ω` with `Re ⟨ω, α^∨⟩` sufficiently negative by
  `exists_integrable_leviPairing_of_eq`. Note that `Λ^{T,Q}φ` is the truncation of `φ` on `M_Q`
  and differs from `φ` in general.
