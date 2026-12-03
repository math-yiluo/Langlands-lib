# Arthur's functions `Γ'^P_Q(H, X)`

Module `Langlands.LinearAlgebra.ArthurCombinatoricsGamma`, namespace
`Langlands.ArthurCombinatorics`. The objects are those of `Langlands.LinearAlgebra.ArthurCombinatorics`
(see its Markdown): a root pairing `P` over `ℝ` on a weight space `M` and a coweight space `N`
(`N` plays the role of `𝔞_0`). For the results that need it, `P` is a crystallographic root
system with a base `b`, and standard parabolic subgroups are recorded by subsets `Θ ⊆ b.support`
of simple roots (`Θ_Q = Δ_0^Q`). The weights `ϖ^P_i = weightCoordinate P Θ_P i`, the projection
`H ↦ H_Q = levelProjection P Θ_Q H` and Arthur's characteristic functions
`τ_Q^R = tau P Θ_Q Θ_R` and `τ̂_R^P = tauHat P Θ_R Θ_P` are taken from there. They are integer
valued (`0` or `1`).

## Sources

- J. Arthur, *The trace formula in invariant form*, Ann. of Math. (2) 114 (1981), 1–74,
  registered as `arthur-1981-trace-formula-invariant-form` (PDF page = printed page), §2:
  - p.13: the functions `Γ'_Q(H, X)`, defined inductively by
    `τ̂_Q(H − X) = ∑_{R ⊇ Q} (−1)^{dim(A_R/Z)} τ̂_Q^R(H) Γ'_R(H, X)`, and the explicit formula
    (2.1), `Γ'_Q(H, X) = ∑_{R ⊇ Q} (−1)^{dim(A_R/Z)} τ_Q^R(H) τ̂_R(H − X)`;
  - p.14: Lemma 2.1. For `X` in a fixed compact set, the support of `H ↦ Γ'_P(H, X)` on
    `𝔞_P/𝔞_G` lies in a fixed compact set.
- J. Arthur, *A trace formula for reductive groups I: terms associated to classes in G(Q)*,
  Duke Math. J. 45 (1978), registered as `arthur-1978-trace-formula-reductive-groups-I`,
  Lemma 6.3, p.940 (Langlands' combinatorial lemma).

Arthur works with `Γ'_Q = Γ'^G_Q` and the sign `(−1)^{dim(A_R/Z)} = (−1)^{dim 𝔞_R^G}`. The module
uses the relative form for standard parabolic subgroups `Q ⊆ P`: replace `G` by `P` and
`dim 𝔞_R^G` by `dim 𝔞_R^P = |Θ_P ∖ Θ_R|`. Taking `Θ_P = b.support` gives Arthur's functions.

## Definition

`gammaPrime P Θ_Q Θ_P H X` is Arthur's formula (2.1) in relative form,

`Γ'^P_Q(H, X) = ∑_{Θ_Q ⊆ Θ_R ⊆ Θ_P} (−1)^{|Θ_P ∖ Θ_R|} τ_Q^R(H) τ̂_R^P(H − X)`,

summed over the subsets `Θ_R` of `Θ_P` containing `Θ_Q`. Arthur defines `Γ'` inductively by the
inversion formula below and then derives (2.1). Here (2.1) is the definition and the inversion
formula is a theorem (`tauHat_sub_eq_sum_gammaPrime`).

## Results

- `gammaPrime_eq_prod` (product formula): for `Θ_Q ⊆ Θ_P`,
  `Γ'^P_Q(H, X) = ∏_{i ∈ Θ_P ∖ Θ_Q} ([α_i(H_Q) > 0] − [ϖ^P_i(H − X) > 0])`.
  Arthur does not state this formula. The proof: write `U = Θ_P ∖ Θ_Q` and `S = Θ_R ∖ Θ_Q`.
  Then `τ_Q^R(H)` is the product over `i ∈ S` of `[α_i(H_Q) > 0]`, and `τ̂_R^P(H − X)` is the
  product over `i ∈ U ∖ S` of `[ϖ^P_i(H − X) > 0]`, with the same form `ϖ^P_i` for every `R`. So
  the sum over `R` is the expansion of the product over `U` (`Finset.prod_add`), with
  `S ↦ Θ_Q ∪ S` as the bijection between subsets of `U` and the `Θ_R`.
- `gammaPrime_ne_zero_iff`: `Γ'^P_Q(H, X) ≠ 0` if and only if, for every `i ∈ Θ_P ∖ Θ_Q`,
  `α_i(H_Q) > 0` is equivalent to `ϖ^P_i(H − X) ≤ 0`. Each factor of the product is
  `1 − 1`, `1 − 0`, `0 − 1` or `0 − 0`. Compare Arthur's description for `GL_3`
  (pp.13–14), where `Γ'` is the algebraic sum of the characteristic functions of the chambers at
  the four vertices of the shaded region.
- `sum_tauHat_mul_tau_eq`: for `Θ_Q ⊆ Θ_S ⊆ b.support`,
  `∑_{Θ_Q ⊆ Θ_R ⊆ Θ_S} (−1)^{|Θ_R ∖ Θ_Q|} τ̂_Q^R(H) τ_R^S(H)` is `1` if `Θ_Q = Θ_S` and `0`
  otherwise. This is Langlands' combinatorial lemma (Arthur 1978, Lemma 6.3, in the Library as
  `langlandsCombinatorial_eq`) at `Λ = 0`. Then every root `α` has `Λ(α^∨) = 0 ≤ 0`, so the sign
  `ε_Q^R(0)` is `(−1)^{|Θ_R ∖ Θ_Q|}` and `φ_Q^R(0, H)` is `τ̂_Q^R(H)`.
- `neg_one_pow_sdiff_mul`: the sign identity
  `(−1)^{|Θ_P ∖ Θ_R|} (−1)^{|Θ_P ∖ Θ_S|} = (−1)^{|Θ_S ∖ Θ_Q|} (−1)^{|Θ_R ∖ Θ_Q|}` for
  `Θ_Q ⊆ Θ_R ⊆ Θ_S ⊆ Θ_P`, used in the inversion.
- `tauHat_sub_eq_sum_gammaPrime` (Arthur's defining relation): for `Θ_Q ⊆ Θ_P ⊆ b.support`,
  `τ̂_Q^P(H − X) = ∑_{Θ_Q ⊆ Θ_R ⊆ Θ_P} (−1)^{|Θ_P ∖ Θ_R|} τ̂_Q^R(H) Γ'^P_R(H, X)`. Insert the
  definition of `Γ'^P_R`, exchange the sums over `Θ_R ⊆ Θ_S`, and apply
  `sum_tauHat_mul_tau_eq` to the inner sum over `Θ_R`. Only the term `Θ_S = Θ_Q` survives.
- `corootForm_coroot_apply`, `corootForm_coroot_self_pos`, `root'_mul_self_le_corootForm`:
  facts about Mathlib's canonical invariant form `B = P.CorootForm` on `N`,
  `B(x, y) = ∑_j α_j(x) α_j(y)` over all roots. These are `B(α_k^∨, y) = d_k α_k(y)` with
  `d_k = B(α_k^∨, α_k^∨)/2 > 0`, and `α_k(y)² ≤ B(y, y)`.
- `exists_abs_root'_le_of_gammaPrime_ne_zero` (Arthur's Lemma 2.1 in linear form): for
  `Θ_Q ⊆ Θ_P ⊆ b.support` there is `C ≥ 0` such that `Γ'^P_Q(H, X) ≠ 0` implies
  `|α_i(H_Q)| ≤ C ∑_{j ∈ Θ_P ∖ Θ_Q} |ϖ^P_j(X)|` for every `i ∈ Θ_P ∖ Θ_Q`. The numbers
  `α_i(H_Q)`, `i ∈ Θ_P ∖ Θ_Q`, are coordinates of the component of `H` in `𝔞_Q^P`. So the
  support of `H ↦ Γ'^P_Q(H, X)`, as a function of that component, lies in a ball whose radius is
  linear in `X`. This contains Arthur's lemma.

## The proof of the support bound

Arthur proves Lemma 2.1 by induction on the dimension of `G`, with auxiliary functions whose
support is a parallelepiped. The proof here is direct. Let `h = H_Q − H_P`, the component of `H`
in `𝔞_Q^P`. Then:

1. `α_k(h) = α_k(H_Q)` for `k ∈ Θ_P` and `α_k(h) = 0` for `k ∈ Θ_Q`.
2. `ϖ^P_k(h) = ϖ^P_k(H)` for `k ∈ Θ_P ∖ Θ_Q`, because `ϖ^P_k` vanishes on the coroots of `Θ_Q`
   (`weightCoordinate_coroot`) and on `𝔞_P`.
3. `h` lies in the coroot span of `Θ_P`, so `h = ∑_{j ∈ Θ_P} ϖ^P_j(h) α_j^∨`. This uses
   `levelProjection_eq_zero_of_mem_corootSpan`.

Hence `B(h, h) = ∑_{k ∈ Θ_P ∖ Θ_Q} d_k ϖ^P_k(h) α_k(h)`. On the support of `Γ'`,
`gammaPrime_ne_zero_iff` gives `ϖ^P_k(h) α_k(h) ≤ ϖ^P_k(X) α_k(h)` for each such `k`. If
`α_k(h) > 0`, then `ϖ^P_k(H) ≤ ϖ^P_k(X)`; if `α_k(h) ≤ 0`, then `ϖ^P_k(H) > ϖ^P_k(X)`. With
`m = max_k |α_k(h)|`, this gives `m² ≤ B(h, h) ≤ (∑_k d_k |ϖ^P_k(X)|) m`, so
`m ≤ ∑_k d_k |ϖ^P_k(X)|`. The constant is `C = ∑_{k ∈ Θ_P ∖ Θ_Q} d_k`.

## Use

Arthur's inversion formula expresses `τ̂_Q(H − T_1 − X)` in terms of `τ̂_Q^R(H − T_1)` and
`Γ'_R(H − T_1, X)`. The support in `H` is compact on the relative split space `𝔞_R/𝔞_G`,
or on `𝔞_R^P` when the upper parabolic is `P`. Integration over that relative space gives
`∫ e^{λ(H)} p(H) Γ'_R(H, X) dH`, which is entire in the exponent `λ`. The relative version
enters the proof that the truncated inner product is polynomial exponential in `T`, as in
Lapid 2011, formula (11), p. 321.

## Provenance

The definition, the inversion formula and the support lemma follow Arthur 1981, §2, in relative
form. The product formula and the direct proof of the support bound are derived here, as
explained above. Langlands' combinatorial lemma is used in the form proved in
`Langlands.LinearAlgebra.ArthurCombinatoricsLanglandsLemma`. The canonical form `P.CorootForm`
and its properties `corootForm_apply_apply`, `corootForm_self_smul_root` and
`toLinearMap_apply_CoPolarization` are Mathlib's
(`Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear`).
