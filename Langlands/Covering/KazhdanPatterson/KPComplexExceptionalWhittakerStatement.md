# The exceptional representations of Kazhdan and Patterson over the complex numbers

The module `Langlands.Covering.KazhdanPatterson.KPComplexExceptionalWhittakerStatement` states
part (c) of Theorem I.6.4 and part (c) of Theorem I.6.5 of Kazhdan and Patterson (§I.6,
pp. 104–105). Over `F = ℂ` and for `r ≤ n`, with `ω` exceptional:

- (I.6.4 c) `V₀(ω') ≅ V(ω') ≅ V(^{w₀}ω')`;
- (I.6.5 c) `V₀(ω')` is isomorphic to `V(ω')`, and `Wh(V(ω')) = ⟨λ_I⟩`: the Whittaker functionals
  are the multiples of the Jacquet integral `λ_I`.

The Lean statement is made for the principal series of `GL_r(ℂ)` itself, since over `ℂ` the cover
is a direct product (see "Reading of the statement"). It asserts that the long intertwining
integral `I_{w₀}` converges absolutely and is a bijection from `V(ω')` onto `V(^{w₀}ω')`, and that
for every nontrivial unitary character `ψ` of `ℂ` the Jacquet integral converges absolutely and
spans the continuous Whittaker functionals on `V(ω')`, and is not zero.

The statement is the proposition `Langlands.KazhdanPatterson.KPComplexExceptionalWhittakerStatement`.
It is not proved here.

## Setting

Matrix size `r = m + 1`. The group is `Langlands.GeneralLinear (m + 1) ℂ` with its `C^∞`
structure `matrixModel ℂ (m + 1)`. The subgroup `N` is `GeneralLinear.upperUnipotent (m + 1) ℂ`,
the upper unipotent matrices, with the subspace topology. The Weyl element `w₀` is
`GeneralLinear.permutation (m + 1) ℂ Fin.revPerm`, the permutation matrix of the longest
permutation `i ↦ m - i`.

The principal series is the Library's `Langlands.Archimedean.principalSeries ℂ (m + 1) χ`
(`Langlands.Representation.Archimedean.StandardModule`) for a family `χ : ℕ → ℂˣ → ℂ`, of which
`χ 0, …, χ m` are used. Its elements are the real-smooth functions `f` on `GL_{m+1}(ℂ)` with

  `f(diag(a) u g) = ∏ᵢ χᵢ(aᵢ) |aᵢ|_ℂ^{m/2 - i} f(g)`  for `u ∈ N`,

where `|x|_ℂ = ‖x‖² = x x̄`. The factor `∏ᵢ |aᵢ|_ℂ^{m/2 - i}` is the square root of the modulus
character of the upper triangular Borel subgroup.

The continuity of functionals uses the Library's `iteratedRightDerivative ℂ Xs f`, the function
`R(X₁) ⋯ R(Xₗ) f` for a word `Xs = [X₁, …, Xₗ]` of real directions `Xᵢ ∈ M_{m+1}(ℂ)` (the empty
word gives `f`), and the unitary group `unitaryCompact ℂ (m + 1) = U(m + 1)`.

## The definitions

- `IsKPComplexExceptional m n χ` says that for every `i < m` and every `z ∈ ℂˣ`,
  `(χ i z / χ (i + 1) z)^n = ‖z‖²`.
- `kpComplexLongIntertwiningIntegral μ f g` is `∫_N f(w₀⁻¹ u g) dμ(u)`, for a measure `μ` on `N`.
- `kpComplexJacquetIntegral ψ μ f` is `∫_N \overline{ψ(∑ᵢ u_{i,i+1})} f(w₀⁻¹ u) dμ(u)`, where
  `ψ(∑ᵢ u_{i,i+1})` is the Library's `Whittaker.standardCharacter ψ m u`.
- `IsKPComplexContinuousWhittaker ψ ℓ`, for a linear form `ℓ` on `principalSeries ℂ (m + 1) χ`,
  is the conjunction of two conditions.
  - Equivariance: if `f'` is the right translate `g ↦ f(g u)` of `f` by `u ∈ N`, then
    `ℓ(f') = ψ(∑ᵢ u_{i,i+1}) ℓ(f)`.
  - Continuity: there are a finite set `S` of words and a constant `C` such that
    `‖ℓ(f)‖ ≤ C B` whenever `‖R(X₁) ⋯ R(Xₗ) f (k)‖ ≤ B` for every word in `S` and every
    `k ∈ U(m + 1)`. Equivalently, `ℓ` is bounded by a constant times the maximum of finitely many
    seminorms `f ↦ sup_{k ∈ U(m+1)} |R(X₁) ⋯ R(Xₗ) f (k)|`. These seminorms define the usual
    Fréchet topology of the smooth principal series. The same form of continuity bound is used in
    `Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesBanachExtension`.

## The statement

`KPComplexExceptionalWhittakerStatement` asserts the following. Let `m` and `n` be natural
numbers with `m + 1 ≤ n`, and let `χ : ℕ → ℂˣ →* ℂˣ` be a family of continuous characters with
`IsKPComplexExceptional m n χ`. Write `V = principalSeries ℂ (m + 1) χ` and
`V' = principalSeries ℂ (m + 1) (i ↦ χ (m - i))`, the principal series of the reversed family
`χ_m, …, χ_0`. Give `N` its Borel σ-algebra, and let `μ` be a Haar measure on `N`. Then:

1. for every `f ∈ V` and every `g`, the function `u ↦ f(w₀⁻¹ u g)` is integrable on `N`;
2. for every `f ∈ V`, the function `g ↦ ∫_N f(w₀⁻¹ u g) dμ(u)` lies in `V'`;
3. if `f ∈ V` and `∫_N f(w₀⁻¹ u g) dμ(u) = 0` for every `g`, then `f = 0`;
4. every `h ∈ V'` is `g ↦ ∫_N f(w₀⁻¹ u g) dμ(u)` for some `f ∈ V`;
5. for every `ψ : UnitaryAdditiveCharacter ℂ` (a continuous nontrivial unitary character of `ℂ`):
   - for every `f ∈ V`, the function `u ↦ \overline{ψ(∑ᵢ u_{i,i+1})} f(w₀⁻¹ u)` is integrable on
     `N`;
   - there is a linear form `jac` on `V` whose value at every `f` is
     `kpComplexJacquetIntegral ψ μ f`; it satisfies `IsKPComplexContinuousWhittaker ψ jac`, it is
     not zero, and every linear form `ℓ` on `V` with `IsKPComplexContinuousWhittaker ψ ℓ` is
     `c • jac` for some `c ∈ ℂ`.

Parts 1–4 say that `I_{w₀}` is defined on `V` and is a bijection `V → V'`. Part 5 says that the
space of continuous Whittaker functionals on `V` for `ψ` is the line spanned by the Jacquet
integral.

## Reading of the statement

- **The cover splits.** In case 3 of §I.6 (`n > 1`, `F = ℂ`) the cover `G̃` is isomorphic to
  `G × μ_n(ℂ)` (p. 101), and the proof of Theorem I.6.4(c) works with this product: "regard `G̃`
  as `G × μ_n(k)`. Then `V(ω) ≅ (W ⊗ χ) × ε`" (p. 104). Since `GL_r(ℂ)` is connected and `μ_n(ℂ)` is
  discrete, there is only one continuous splitting. A genuine function on `G × μ_n(ℂ)` is
  determined by its restriction to `G`, and this restriction identifies `V(ω')` with a principal
  series of `GL_r(ℂ)`. The statement is made for that principal series. Over `ℂ` the group
  `H̃_*` is all of `H̃ ≅ H × μ_n(ℂ)`, every element of `H` is an `n`-th power, and `ω` and `ω'`
  coincide (p. 101). So `ω'` is `ε` on `μ_n(ℂ)` and the character `diag(a) ↦ ∏ᵢ χᵢ(aᵢ)` on `H`.
- **The normalization.** The space `V(ω')` of p. 101 consists of the smooth `f` with
  `f(bg) = (ω'μ)(b) f(g)` for `b ∈ B̃_*`, with `ω'` trivial on the unipotent radical. Here `μ` is
  the square root of the modulus character, as in §I.1 (p. 58). This is the defining condition of
  `principalSeries ℂ (m + 1) χ`. The source's `V(^{w₀}ω')` is the principal series of the
  conjugate character `t ↦ ω'(w₀⁻¹ t w₀)`, the reversed family `χ_m, …, χ_0`, which is `V'`.
- **The exceptional condition.** The source calls `ω` exceptional if `ω_α^n = |·|_F` for every
  positive simple root `α` (p. 104), where `|z|_ℂ = z z̄` (p. 101). The root character `ω_α^n` is
  taken "as before" (p. 101): `ω` applied to the lift of `h_α(x)^n = h_α(x^n)`, as in §I.1 (p. 59).
  Over `ℂ` the splitting is a homomorphism, and `ω_α^n` is the `n`-th power of
  `ω_α(x) = ω(h_α(x))` (p. 103). For `α = (i, i+1)` the condition is
  `(χᵢ(x)/χᵢ₊₁(x))^n = |x|_ℂ`, which is `IsKPComplexExceptional m n χ`. A continuous homomorphism from `ℂˣ` to `μ_n(ℂ)` is trivial,
  because `ℂˣ` is connected. So for continuous characters the condition says
  `χᵢ/χᵢ₊₁ = |·|_ℂ^{1/n}`.
- **The operator `I'_{w₀}`.** The source defines `V₀(ω')` as the image of `V(ω')` under the
  normalized operator `I'_{w₀}` (p. 104), where
  `I'_w = ∏_{α > 0, wα < 0} (|n|_F^{-1/2} L(|·|_F ω_α^n) L(ω_α^n)^{-1}) I_w` (p. 103) and
  `L(|·|_ℂ^s) = (2π)^{1-s} Γ(s)` (p. 101). At an exceptional `ω`, a positive root `α` of height
  `h` has `ω_α^n = |·|_ℂ^h`. Its factor is `n^{-1} (2π)^{-h} Γ(h + 1) / ((2π)^{1-h} Γ(h))
  = h/(2πn)`, which is finite and nonzero. So `I'_{w₀}` is a nonzero multiple of `I_{w₀}`, with the
  same kernel and the same image. The Lean statement uses the integral `I_{w₀}` of p. 101.
- **Theorem I.6.4(c).** Since `V₀(ω') = I'_{w₀}(V(ω'))`, parts 2–4 give `V₀(ω') = V(^{w₀}ω')`, and
  `I_{w₀}` is a `G`-equivariant linear bijection `V(ω') → V₀(ω')`. These are the two isomorphisms
  of (c). The Lean statement asserts them as linear bijections given by `I_{w₀}`. It does not
  state the equivariance, which follows from the formula for `I_{w₀}`, or the continuity of the
  bijection.
- **Whittaker functionals.** The source defines `⟨λ_η, f⟩ = ∫_{N*_+} ē(n) f(η w₀⁻¹ n) dn` for a
  non-degenerate character `e` of `N*_+`, a dominant `ω` and `η ∈ H̃`, and `Wh(V)` as "the space of
  all Whittaker functionals on `V`" (p. 104). The Lean statement takes `η = I`, the identity and `e(n) = ψ(∑ᵢ n_{i,i+1})` for a
  nontrivial unitary character `ψ` of `ℂ`. Every non-degenerate character of `N` is
  `n ↦ ψ(∑ᵢ cᵢ n_{i,i+1})` with `cᵢ ∈ ℂˣ`, and conjugation by a diagonal matrix carries it to one
  with all `cᵢ = 1`. The Lean statement reads the Whittaker functionals on the Fréchet space
  `V(ω')` as the continuous ones, which is the condition `IsKPComplexContinuousWhittaker`.
- **Measures and characters.** The source takes the measure associated with `dz ∧ dz̄` on `ℂ`
  (p. 102) and, for
  Theorem I.6.6, the character `e(z) = exp(2πi(z + z̄))` (p. 105). The statement quantifies over
  every Haar measure `μ` on `N` and every `ψ`. Each assertion is unchanged when `μ` is replaced by
  a positive multiple, so it holds for one Haar measure if and only if it holds for all of them.
- **Small cases.** `m + 1 ≤ n` is the source's `r ≤ n`. For `n = 1` it forces `m = 0`. Then the
  group is `GL_1(ℂ)`, `N` is trivial, `IsKPComplexExceptional` is vacuous, `V` is the line spanned
  by `χ 0`, and all five parts hold directly.

## Comparison with the sources

- Kazhdan–Patterson §I.6, pp. 100–105. Theorem I.6.4 (p. 104) has an initial statement and parts
  (a)–(c), and Theorem I.6.5 (pp. 104–105) has parts (a)–(c). This module states part (c) of each
  theorem, the case `F = ℂ`, `r ≤ n`. It does not state the initial assertion of Theorem I.6.4
  (`V₀(ω')` is the unique irreducible subrepresentation of `V(^{w₀}ω')` and the unique irreducible
  quotient of `V(ω')`), parts (a) and (b) of either theorem, or the Remark after Theorem I.6.5.
- The proof of Theorem I.6.5(c) in the source is the sentence "c) is well-known (see, e.g. [44],
  Corollary to Theorem 2.2 which is much stronger)" (p. 105). Its reference [44] is F. Shahidi,
  *Whittaker models for real groups*, Duke Math. J. 47 (1980), 99–125.

## The expected proof

1. By connectedness of `ℂˣ`, `χᵢ/χᵢ₊₁ = |·|_ℂ^{1/n}`, so `χᵢ/χⱼ = |·|_ℂ^{(j-i)/n}` for `i < j`.
2. The real parts of the exponents of `χ` decrease strictly along the diagonal, so `χ` is in the
   region of absolute convergence of `I_{w₀}` (Proposition I.6.1, p. 102: `⟨α, σ(ω)⟩ > 0` for the
   positive roots `α` with `w₀α < 0`) and of the Jacquet integral. Both integrals are then
   bounded by a constant times `sup_{U(m+1)} |f|`. This gives parts 1 and 2, the first half of
   part 5, and the continuity of `jac`. Its equivariance follows from the right invariance of
   `μ`.
3. For `0 < j - i ≤ m < n` the exponent `(j - i)/n` is not an integer. The source argues that
   for `r ≤ n` no root `α` has `(μ^{1/n})_α = |·|_F`, so the principal series is "a non-degenerate
   representation in a complementary series" (p. 104), and it is irreducible. The operator
   `I_{w₀}` is not zero: `(I_{w₀} f)(1) > 0` for `f ≥ 0` supported in the big cell and nonzero
   there. A nonzero intertwining operator between the irreducible representations `V` and `V'` is then injective
   with dense image. Surjectivity onto `V'` (part 4) needs that its image is closed, for example
   from the Casselman–Wallach theory of smooth representations of moderate growth.
4. The uniqueness of continuous Whittaker functionals on a smooth principal series of `GL_r(ℂ)`,
   with the Jacquet integral as a generator, is the theorem the source cites from its
   reference [44]. The Jacquet integral is not zero: it is nonzero on a function supported in the
   big cell `B w₀ N`.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed
  page − 33.
  - §I.6, printed p. 100 (PDF p. 67): the three cases.
  - Printed p. 101 (PDF p. 68): `G̃ ≅ G × μ_n(F)` in cases 1 and 3, `H̃_* = H̃`, `|z|_ℂ = z z̄`,
    `V(ω')`, `I_w`, the L-factors.
  - Printed p. 102 (PDF p. 69): Proposition I.6.1 and the Remark on measures after Lemma I.6.2.
  - Printed p. 103 (PDF p. 70): `I'_w` and `ω_α(x) = ω(h_α(x))`.
  - Printed p. 104 (PDF p. 71): the exceptional condition, `V₀(ω')`, Theorem I.6.4 and its proof,
    the integrals `λ_η`, `Wh(V)`, Theorem I.6.5(a), (b).
  - Printed p. 105 (PDF p. 72): Theorem I.6.5(c) and its proof, the Remark after it, the character
    `e(z) = exp(2πi(z + z̄))` fixed for Theorem I.6.6.
  - §I.1, printed p. 58 (PDF p. 25): `μ`, the square root of the modulus character; printed p. 59
    (PDF p. 26): the root characters.
