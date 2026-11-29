# The difference operator of Bernstein–Lapid §8.5 for standard parabolics

## Statements

`aeval_eq_zero_of_dvd`: for an endomorphism `T` of a complex vector space, a vector `v` and complex
polynomials `D ∣ D'`, if `D(T) v = 0` then `D'(T) v = 0`.

`exists_difference_of_standard` assumes the two Library statements
`EisensteinConstantTermStatement` and `ConstantTermSplitComponentFinitenessStatement`. Its setting
is that of `IntertwiningConstantTermDifferenceStatement`:

- `G` is affine over a number field `F`, locally of finite type and connected reductive;
- `p : P → G` is a closed immersion with `P` affine, with a root presentation
  `r : ParabolicRootPresentation p l a` (Levi `l : M → P`), where `r.data.i` and `r.data.f` are
  monomorphisms, the relative Weyl group of `r.data.i` is finite, and `A`, `r.data.T` are split
  tori; `iU : U → P` is a geometric unipotent radical;
- `q : Q → G` is a closed immersion with `Q` affine that is a parabolic subgroup; `iV : V → Q` is
  a geometric unipotent radical with `V` affine and `iV ≫ q` a closed immersion; `l' : M' → Q` is
  a rational Levi subgroup; the multiplication `M' × V → Q` is an isomorphism; and `π' : Q → M'`
  satisfies `l' ≫ π' = 𝟙`;
- `K` is a maximal compact subgroup of `G(𝔸)` with Iwasawa coverage for `P` and for `Q`
  (`IsIwasawaCompact p K`: `K` is compact and `P(𝔸) K = G(𝔸)`, and likewise for `q`), and `rho`
  is a matrix representation of `G` that is a closed subgroup.

Additional hypotheses, which make the data standard:

- `Qf` is a finite set of simple roots for `r.data.i` and `r.data.ν`, and the images of `q` and of
  `l' ≫ q` are `standardParabolic` and `standardLevi` of `rootSet r.data.i r.data.ν Qf`;
- the representative is a point `n ∈ normalizerPoints r.data.i`, and
  `IsWeylConjugation p l q l' n c`;
- `K` has Iwasawa coverage for the minimal standard parabolic
  `Standard.parabolicHom r.data.i r.data.ν ∅`.

Let `φ_j`, for `j` in a finite type, be functions automorphic on `U(𝔸)M(F) \ G(𝔸)` for the
infinite part of `K` (`IsAutomorphicFunctionOn`). Conclusion: there are a point `t ∈ G(𝔸)`, a
polynomial `f`, a number `k` and functions `root m`, `m < k`, on the parameters of `P` such that

- `t` is the image of a point of `Q(𝔸)`;
- every `root m` is differentiable in every linear coordinate system;
- some parameter `λ₀` has `f(root m λ₀) ≠ 0` for all `m`;
- for some `R₀`, every `R₀`-regular `λ` and every `j`,
  `IsTranslationPolynomialSolution t f (M(n, λ)φ_j)` and
  `IsTranslationPolynomialSolution t (∏_m (X - root m λ)) (m_Q^{-wλ} C_Q E(φ_j, λ) - M(n, λ)φ_j)`.

Here `M(n, λ)φ_j` is `hK.intertwiningOperator hK' iU l iV c π' n φ_j λ`, the height power
`m_Q^{-wλ}` is `hK'.heightPower (-weylParameter l c π' λ)`, and `C_Q` is
`subgroupConstantTerm F (iV ≫ q)`.

This is the conclusion of `IntertwiningConstantTermDifferenceStatement`, with the same `t`, `f`,
root functions and `R₀` for all `φ_j`, and with the additional information on `t`.

The proof follows the argument of J. Bernstein and E. Lapid, *On the meromorphic continuation of
Eisenstein series*, J. Amer. Math. Soc. 37 (2024), §8.5, pp. 224–225. There, by the constant-term
formula (6.17), the constant term along `Q` of `E(φ, λ)`, twisted by `-wλ`, is `M(w, λ)φ` plus the
terms of the elements `w' ∈ {}_Q W_P \ {w}`; a difference operator `D(λ)` annihilates these
terms, and `f(T_a) = 0` on the space containing `M(w, λ)φ` for a polynomial `f` independent of
`λ`. The formal proof differs in two respects. Its annihilating polynomials are obtained from the
finite dimensionality of spans of translates (module `ExponentPolynomial`) and not from exponents,
and the separation of the roots uses the torus point of the module `WeylSeparation` in place of
the lemma on regular elements.

## Convention on automorphy

In this page, "`φ` is automorphic on `U(𝔸)M(F) \ G(𝔸)` for the infinite part of `K`" abbreviates
`IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F p iU l)
(K.comap (ofInfinite F G).toMonoidHom) rho φ`. Here `hsmooth : SmoothOfRelativeDimension d G.X.hom`
and `hcalc : AdelicDifferentialCommutator F G hsmooth` are the data that definition takes, and they
are explicit arguments of the statements below, as is the matrix representation
`rho : MatrixRepresentation G (Fin N)`.

## Proof

For `aeval_eq_zero_of_dvd`, write `D' = D R`; then `D'(T) v = R(T) (D(T) v) = 0`.

For `exists_difference_of_standard`, write `i = r.data.i`, `ν = r.data.ν`, and let `Pf` be the finite set of simple roots with
`rootSet i ν Pf = r.data.J`, so that the images of `p` and `l ≫ p` are the standard parabolic and
Levi of `Pf`. The torus factors through `M` and `M'` by `standardLeviTorusFactor`; call the
factorization through `M'` `τ'`.

1. `exists_standardFamily` (module `StandardFamily`) gives summands `S_a` indexed by
   `a ∈ Unit ⊕ I`, with `I` finite, whose representatives are double coset representatives and
   whose summand at the extra index `∗` is `ConstantTermSummand.ofWeylConjugation` for `n`.
2. `ParabolicRootPresentation.exists_separating_torusPoint` (module `WeylSeparation`) gives a real
   parameter `μ₀` and a point `τt` in the intrinsic positive subgroup of the torus such that
   `t = i(τt)` commutes with the image of `M'(𝔸)`, with the separation property used in step 6.
   The point `t` is the image of `l'(τ'(τt)) ∈ Q(𝔸)`. Put `y₀ = l(c(τ'(τt)))`; its image in
   `G(𝔸)` is `n⁻¹ t n`.
3. For every `a` and `j`, `ConstantTermSummand.exists_annihilation_exp` (module
   `SummandExponent`) gives `D_{a,j}` with `D_{a,j} ≠ 0`, `D_{a,j}(0) ≠ 0` and `κ_{a,j} ≠ 0` such
   that `∏_r (X - κ_{a,j} e^{A_a(λ)} r)`, over the roots `r` of `D_{a,j}`, annihilates
   `m_Q^{-wλ} · S_a.term φ_j λ` under left translation by `t`, where
   `A_a(λ) = ⟨H(x_a) - H(y₀), λ⟩` and `x_a = S_a.torusPoint τt`, at every `λ` where the summand is
   integrable and summable.
4. For every `j`, `exists_constantTerm_eq_sum_summands` (module `Family`) gives a threshold `R_j`
   above which the integrability and summability hold and
   `C_Q E(φ_j, λ) = ∑_a S_a.term φ_j λ`. That theorem gives integrability at the points `γ_c g`;
   applied to `γ_c⁻¹ g` for one class `c`, it gives integrability at every `g`. Put `R₀ = ∑_j |R_j|`, which is at least every `R_j`
   (`ParabolicRootPresentation.IsRegularParameter.mono`).
5. The extra summand. The images of `x_∗` and `y₀` in `G(𝔸)` are both `n⁻¹ t n`
   (`ConstantTermSummand.map_torusPoint`), and `p` is injective on adelic points, so
   `x_∗ = y₀` and `A_∗ = 0`. By `ConstantTermSummand.ofWeylConjugation_term_eq` (module
   `IdentitySummand`), `S_∗.term φ_j λ` is the intertwining integral
   `hK.intertwiningIntegral iU (iV ≫ q) n φ_j λ`. The Library operator
   `IsIwasawaCompact.intertwiningOperator` is by definition the height power `m_Q^{-wλ}` times
   this integral, so `m_Q^{-wλ} · S_∗.term φ_j λ = M(n, λ)φ_j`. Let
   `f = ∏_j ∏_r (X - κ_{∗,j} r)` over the roots `r` of `D_{∗,j}`; it is monic, hence nonzero. By
   step 3 the `j`-th factor annihilates `M(n, λ)φ_j` for `R₀`-regular `λ`, and so does `f`
   (`aeval_eq_zero_of_dvd`).
6. The other summands. By steps 4 and 5, for `R₀`-regular `λ`,
   `m_Q^{-wλ} C_Q E(φ_j, λ) - M(n, λ)φ_j = ∑_{a ∈ I} m_Q^{-wλ} · S_a.term φ_j λ`. For `a ∈ I` the
   representative `w_a` is a normalizer point outside the double coset of `n`, because the
   representatives of distinct indices lie in distinct double cosets; the separation property of
   step 2 then gives that `A_a(parameterOfReal μ₀)` is the real number
   `realParameterPairing μ₀ (H(x_a) - H(y₀))` and is nonzero.
7. `exists_roots_of_terms` (module `Assembly`), applied with the polynomial `f`, the constants
   `κ_{a,j}`, the linear forms `A_a`, the polynomials `D_{a,j}` for `a ∈ I`, the set of
   `R₀`-regular parameters and the point `parameterOfReal μ₀`, gives the root functions, their
   differentiability, a parameter at which none of them is a root of `f`, and the annihilation of
   the differences. `isTranslationPolynomialSolution_iff` converts the annihilations into
   `IsTranslationPolynomialSolution`.
