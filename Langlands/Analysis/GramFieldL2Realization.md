# `L²` realization of a Hilbert space from a measurable field of Gram matrices

Module `Langlands.Analysis.GramFieldL2Realization` turns an integral formula for inner
products into an isometric realization by square integrable vector fields. Let `μ` be a
measure on a measurable space `Z` and `z ↦ K z` a field of positive semidefinite kernels on `ℕ`
(`K z : PositiveKernel ℕ`, from `Langlands.Analysis.PositiveKernelHilbert`) whose entries
`z ↦ K z i j` are measurable and whose diagonal entries `z ↦ K z n n` are integrable. Then:

> the Cholesky rows `z ↦ choleskyVector (K z) n` (module `Langlands.Analysis.MeasurableCholesky`)
> define elements `choleskyField μ K hK hint n` of `L²(μ; ℓ²(ℕ))`
> (`Lp (lp (fun _ : ℕ => ℂ) 2) 2 μ`) with `⟪choleskyField … i, choleskyField … j⟫ = ∫ K z i j dμ`
> (`inner_choleskyField`);
>
> if vectors `f n` of a complex Hilbert space `H` satisfy `⟪f i, f j⟫ = ∫ K z i j dμ` for all
> `i j`, there is a bounded operator `T : H →L[ℂ] L²(μ; ℓ²(ℕ))` with `T (f n) = choleskyField … n`
> for all `n`, `‖T x‖ = ‖x‖` on the closed span of the `f n`, and `T x = 0` whenever `x` is
> orthogonal to every `f n` (`exists_gramFieldRealization`).

The module also proves two transfer statements. First, for a single kernel `K`, proportional
rows `K i' j = conj c * K i j` (for all `j`) give pointwise equal Cholesky rows
`choleskyVector K i' = c • choleskyVector K i` (`choleskyVector_eq_smul_of_kernel`). For a
field, proportionality of the kernel rows for `μ`-almost every `z` gives almost everywhere
equality of the `L²` representatives: `choleskyField … i'` agrees `μ`-a.e. with
`z ↦ c z • choleskyField … i z` (`choleskyField_ae_eq_smul`). Second, let
`T : H →L[ℂ] L²(μ; E)` and `A : H →L[ℂ] H` be continuous linear maps and `c : Z → ℂ` an a.e.
strongly measurable, essentially bounded function. If `T (A v)` agrees `μ`-a.e. with
`z ↦ c z • (T v) z` for each vector `v` of a family, the same a.e. relation holds for every
vector of the closed complex span of the family (`ae_eq_smul_of_mem_closure_span`). In
particular an eigenvector `A x = t • x` in that closed span satisfies
`c z • (T x) z = t • (T x) z` for `μ`-almost every `z` (`ae_smul_eq_of_eigen`).

## Source and origin

The construction is a concrete form of the direct integral of a measurable field of Hilbert
spaces and of its identification with a space of `ℓ²`-valued square integrable functions:
G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2015, §7.4
(file of `folland-2015-abstract-harmonic-analysis-second`). The direct integral, with inner
product `⟨f, g⟩ = ∫ ⟨f(α), g(α)⟩_α dμ(α)`, is defined on printed p. 241 (PDF p. 254). By
Proposition 7.21 (printed p. 242, PDF p. 255), a measurable orthonormal frame from
Proposition 7.19 identifies it with a sum of spaces `L²(A_m, μ, ℂ^m)` and `L²(A_∞, μ, ℓ²)`.
Here the fibres are not given in advance. The fibre at `z` is the Hilbert space spanned by
vectors with Gram matrix `K z`. The Cholesky rows of `MeasurableCholesky` realize all fibres
inside the single space `ℓ²(ℕ)`, so no partition by fibre dimension is needed. The statements
`exists_gramFieldRealization`, `choleskyField_ae_eq_smul` and the multiplier transfer lemmas are
derived here and do not appear in this form in Folland.

The intended application is the spectral decomposition of Mœglin–Waldspurger, *Le spectre
résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §II.3, printed pp. 647–649 (PDF pp. 44–46). Its
inputs are the sections of §II.1, printed p. 644 (PDF p. 41): for an inducing triple
`(M, V, ρ)`, the space written with a bold `I`, here `𝐈(ρ)`, consists of the holomorphic,
Paley–Wiener, `K`-finite functions `φ : X(M) → I(ρ)`, and the value `φ(s)` is identified with
an element of `I(ρ, s)`. On p. 647 (§II.2), for a second triple `(M', V', ρ')` and sections
`φ ∈ 𝐈(ρ)`, `φ' ∈ 𝐈(ρ')`, the source defines the truncated contribution `⟨φ', φ⟩_p^T` of a
parameter `p`. On p. 648 this contribution is rewritten as
`⟨φ', φ⟩_p^T = c_p ∫^T_{Z(p)} ⟪A'_p φ'(z), A_p φ(z)⟫ d_p z`. The line introducing this
identity on p. 648 prints `φ' ∈ 𝐈(ρ̄')`, with a bar over `ρ`. The definition on p. 647 and the
primed class map and Théorème (i) on p. 649 use `φ' ∈ 𝐈(ρ')`, and this page follows that
reading. Here `A_p φ` and `A'_p φ'` are
functions on `Z(p)` with values in `I(J_p)`, the measure `d_p z` on `Z(p)` is deduced from
`d_p s`, and `∫^T` is the cutoff integral. The foot of p. 648 introduces the class `{p}` of
`p`: the set, with multiplicities, of the parameters `τp` for the permutations `τ` that permute
the intervals of `p` and are increasing on each of them. On p. 649 the space `L_{p}` consists
of the collections `Φ_{p} = {Φ_q ; q ∈ {p}}` of measurable functions `Φ_q : Z(q) → Ī(J_q)`
(the source writes `I` with a bar here) that satisfy the compatibility (1) of p. 648, `Φ_{τq}(τz) = M(τ, J_q, z) Φ_q(z)`, and for which
the diagonal value `∑_{q ∈ {p}} c_q ∫_{Z(q)} ⟪Φ_q(z), Φ_q(z)⟫ d_q z` of the weighted Hermitian
form is finite. This module proves only the abstract Gram-to-`L²` realization and the transfer
statements above. It does not formalize the sections `𝐈(ρ)`, the spaces `L_{p}`, the maps
`A_p` or the cutoff.

## Declarations

| Declaration | Content |
| --- | --- |
| `choleskyVector_eq_smul_of_kernel` | for `K : PositiveKernel ℕ`, if `K i' j = conj c * K i j` for all `j`, then `choleskyVector K i' = c • choleskyVector K i` |
| `norm_choleskyVector_sq` | `‖choleskyVector K n‖ ^ 2 = Re (K n n)` |
| `memLp_choleskyVector` | under the measurability and integrability hypotheses, `z ↦ choleskyVector (K z) n` is in `L²(μ; ℓ²(ℕ))` |
| `choleskyField μ K hK hint n` | the class of `z ↦ choleskyVector (K z) n` in `Lp (lp (fun _ : ℕ => ℂ) 2) 2 μ` |
| `choleskyField_ae_eq` | `choleskyField μ K hK hint n` agrees `μ`-a.e. with `z ↦ choleskyVector (K z) n` |
| `inner_choleskyField` | `⟪choleskyField μ K hK hint i, choleskyField μ K hK hint j⟫ = ∫ z, K z i j ∂μ` |
| `choleskyField_ae_eq_smul` | if `K z i' j = conj (c z) * K z i j` for all `j`, for `μ`-a.e. `z`, then `choleskyField … i'` agrees a.e. with `z ↦ c z • choleskyField … i z` |
| `exists_gramFieldRealization` | the realization statement quoted above (`H` complete) |
| `mulL2 μ c` | for `c ∈ L^∞(μ)`, multiplication by `c` as a bounded operator on `L²(μ; E)`, `E` a complex inner product space (Mathlib's `ContinuousLinearMap.holderL` applied to scalar multiplication) |
| `mulL2_ae_eq` | `mulL2 μ c g` agrees a.e. with `z ↦ c z • g z` |
| `ae_eq_smul_of_mem_closure_span` | for bounded operators `T : H →L[ℂ] L²(μ; E)` and `A : H →L[ℂ] H`, a family `v : ι → H`, and an a.e. strongly measurable `c : Z → ℂ` with `‖c z‖ ≤ C` a.e.: if `T (A (v i))` agrees a.e. with `z ↦ c z • T (v i) z` for every `i`, the same holds for every `x` in the closed span of the `v i` |
| `ae_smul_eq_of_eigen` | under the same hypotheses, if moreover `A x = t • x`, then `c z • (T x) z = t • (T x) z` for `μ`-a.e. `z` |

## Proof

*Rows.* For `choleskyVector_eq_smul_of_kernel`, put `u = choleskyVector K i' - c • choleskyVector K i`.
By `inner_choleskyVector` of `MeasurableCholesky` and the hypothesis on the rows of `K`,
`⟪u, choleskyVector K j⟫ = K i' j - conj c * K i j = 0` for every `j`. Expanding the second
argument of `⟪u, u⟫` then gives `⟪u, u⟫ = 0`, so `u = 0`. The norm identity is
`inner_choleskyVector` on the diagonal.

*Square integrability.* `stronglyMeasurable_choleskyVector` gives strong measurability of the
rows. The squared norm `Re (K z n n)` is integrable as the real part of an integrable function,
so `memLp_two_iff_integrable_sq_norm` applies. `inner_choleskyField` is `L2.inner_def` followed
by `inner_choleskyVector` at almost every point.

*Realization.* The set `S` of pairs `(f n, choleskyField … n)` in `H × L²(μ; ℓ²(ℕ))` has equal
inner products in both coordinates by `inner_choleskyField` and the hypothesis. The Library
module `Langlands.Analysis.InnerProductGraphExtension` then gives a bounded operator `T₁` with
`T₁ (f n) = choleskyField … n` (`exists_continuousLinearMap_of_inner_eq`). It also gives
`⟪T₁ x, T₁ x⟫ = ⟪x, x⟫` for `x` in the span of the `f n`, because `(x, T₁ x)` lies in the span
of `S` (`inner_snd_eq_inner_fst_of_mem_span`). The two continuous functions `‖T₁ x‖` and `‖x‖`
therefore agree on the closed span `D`. The operator `T = T₁ ∘ P_D`, with `P_D` the orthogonal
projection onto `D` (`Submodule.starProjection`), fixes the values on the `f n` and on `D`.
It vanishes on `Dᗮ`, and a vector orthogonal to every `f n` lies in `Dᗮ` by
`Submodule.orthogonal_closure`.

*Multipliers.* Essential boundedness makes `c` an element of `L^∞(μ)` (`memLp_top_of_bound`), so
`M = mulL2 μ c` is a bounded operator on `L²(μ; E)` acting a.e. as `z ↦ c z • g z`
(`ContinuousLinearMap.coeFn_holder`). The hypothesis says that `T ∘ A - M ∘ T` vanishes on every
`v i`. Its kernel is a closed subspace (`ContinuousLinearMap.isClosed_ker`), so it contains the
closed span (`Submodule.topologicalClosure_minimal`). For an eigenvector, `T (A x) = t • T x`
and `Lp.coeFn_smul` give the pointwise equation.
