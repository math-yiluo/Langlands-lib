# Annihilation of one term of the constant-term formula

`exists_aeval_term_eq_zero` treats a twisted summand
`g ↦ χ(g) ∑'_c I(γ_c g)`, `I(g) = ∫ ψ_λ(w⁻¹ v g) dv`,
of the constant-term formula of J. Bernstein and E. Lapid, *On the meromorphic continuation of
Eisenstein series*, J. Amer. Math. Soc. 37 (2024), (6.17), p. 208. Here `c` runs over
`RelativeRationalCosets F q₁ q`, the right cosets of `Q₁(F) ∩ Q(F)` in `Q(F)`, and `γ_c` is the
chosen representative of `c` in the rational image of `Q`.

## Statement

Setting: `G` is an affine group scheme locally of finite type over a number field `F`;
`q : Q → G`, `l' : M' → Q`, `iV : V → Q` are homomorphisms with `iV ≫ q` a closed immersion;
`p₁ : P₁ → G` is a closed immersion with `P₁` affine, and `iU₁ : U₁ → P₁`, `l₁ : M₁ → P₁`,
`q₁ : Q₁ → G`, `iV₁ : V₁ → Q₁`, `l₁' : M₁' → Q₁` are homomorphisms, with `V₁` an affine scheme
whose structure morphism is affine and locally of finite type, and `iV₁ ≫ q₁` a closed immersion.

Hypotheses on the groups:

- the multiplication `subgroupMultiplication l' iV : M' × V → Q` is an isomorphism, and the image
  of `iV` is normal in `Q`;
- `(w, c)` is a Weyl conjugation `IsWeylConjugation p₁ l₁ q₁ l₁' w c`;
- the images of `iU₁` in `P₁` and of `iV₁` in `Q₁` are normal; `iU₁ ≫ p₁` is a closed subgroup of
  `G`; `U₁` is unipotent; `V₁` is smooth, connected and unipotent;
- the adelic points of the image of `iV ≫ q` are contained in those of the image of `iV₁ ≫ q₁`.

Hypotheses on the point: `m ∈ M₁'(𝔸)` and `m₀ ∈ M'(𝔸)` have the same image `t` in `G(𝔸)` (under
`l₁' ≫ q₁` and `l' ≫ q`), and `t` commutes with the image of every point of `M'(𝔸)`. Write `x` for
the image of `c(m)` in `P₁(𝔸)` under `l₁`.

Conclusion: there is a constant `κ ≠ 0` such that for

- every subgroup `K` with `IsIwasawaCompact p₁ K` (`K` is compact and `P₁(𝔸) K = G(𝔸)`),
- every continuous `ψ` left invariant under the image of `U₁(𝔸)`,
- every polynomial `D ≠ 0` with `IsTranslationPolynomialSolution (p₁(x)) D ψ`,
- every parameter `λ` of `P₁`, every function `χ` and every `h ≠ 0` with `χ(tᵏ g) = hᵏ χ(g)` for
  all `k ∈ ℕ` and `g`,
- provided the intertwining integrand of `ψ` at `λ` is integrable at every `g` and
  `c ↦ I(γ_c g)` is summable for every `g`,

the product `∏_r (X - κ x^λ h r)` over the multiset of roots `r` of `D`, evaluated at the left
translation by `t`, annihilates `g ↦ χ(g) ∑'_c I(γ_c g)`.

## Proof

Let `κ` be given by `IsIwasawaCompact.exists_aeval_intertwiningIntegral_eq_zero` (module
`Translation`) for `m`. That theorem shows that `D((κ x^λ)⁻¹ X)`, evaluated at the left
translation by the image of `m`, which is `t`, annihilates `I`.

The function `I` is left invariant under the adelic points of the image of `iV₁ ≫ q₁`
(`IsIwasawaCompact.intertwiningIntegral_radical_mul`), hence under the subgroup `V(𝔸)` of adelic
points of the image of `iV ≫ q`. Each `γ_c` is in the rational image of `Q`, so by
`exists_rationalImage_levi_mul_radical` it is `m' v` with `m'` in the rational image of `M'` and
`v` in that of `V`, in particular `v ∈ V(𝔸)`. The element `m'` commutes with `t` by the hypothesis
on `t`, and conjugation by `m'` and by `t` carries `V(𝔸)` into itself because both are images of
points of `Q(𝔸)` and the image of `iV` is normal (`conj_mem_adelicPoints_range`). Hence
`apply_mul_pow_mul_eq_of_leftInvariant` (module `Summation`) gives
`I(γ_c tᵏ z) = I(tᵏ γ_c z)` for all `k` and `z`, and `aeval_leftTranslationEnd_tsum_eq_zero`
(module `Summation`) shows that `D((κ x^λ)⁻¹ X)` annihilates `g ↦ ∑'_c I(γ_c g)`.

By `aeval_comp_leftTranslationEnd_mul_eq_zero` (module `Roots`), `D((κ x^λ h)⁻¹ X)` annihilates
the product with `χ`, and since `κ x^λ h ≠ 0` and `D ≠ 0`, `aeval_prod_roots_eq_zero_of_comp`
(module `Roots`) replaces it by the product `∏_r (X - κ x^λ h r)`.
