# The conclusion of the difference statement for one set of data

The data are those of `IntertwiningConstantTermDifferenceStatement`: `G` is affine over a number
field `F` and locally of finite type, `p : P → G` is a homomorphism,
`r : ParabolicRootPresentation p l a` is a root presentation of `P` with Levi `l : M → P` (with
`r.data.i` and `r.data.f` monomorphisms, a finite relative Weyl group, and `A`, `r.data.T` split
tori), `q : Q → G` is a closed immersion with `Q` affine, `iU : U → P` and `iV : V → Q` are
homomorphisms with `V` affine and `iV ≫ q` a closed immersion, `π' : Q → M'` and `c : M' → M` are
homomorphisms, and `w` is a rational point of `G`. In
`IntertwiningConstantTermDifferenceStatement` the homomorphism `p` is a closed immersion and `P` is
affine; the two declarations of this module do not assume this.

- `DifferenceConclusion r hA hT q iU iV π' w c hK hK' φ`, for a subgroup `K` with Iwasawa coverage
  for `P` (`hK : IsIwasawaCompact p K`: `K` is compact and `P(𝔸) K = G(𝔸)`) and for `Q` (`hK'`)
  and a function `φ`, is the existential conclusion of
  `IntertwiningConstantTermDifferenceStatement` with the same body: there are a point `t ∈ G(𝔸)`,
  a polynomial `f`, a number `k` and functions `root j`, `j < k`, on the parameters of `P` such
  that every `root j` is differentiable in every linear coordinate system, some parameter `λ₀`
  has `f(root j λ₀) ≠ 0` for all `j`, and for some `R₀` and every `R₀`-regular `λ`,
  `IsTranslationPolynomialSolution t f (M(w, λ)φ)` and
  `IsTranslationPolynomialSolution t (∏_j (X - root j λ)) (m_Q^{-wλ} C_Q E(φ, λ) - M(w, λ)φ)`.
  Here `M(w, λ)φ` is `hK.intertwiningOperator hK' iU l iV c π' w φ λ`, `m_Q^{-wλ}` is
  `hK'.heightPower (-weylParameter l c π' λ)` and `C_Q` is `subgroupConstantTerm F (iV ≫ q)`.
  The definition is an abbreviation internal to this proof.
- `DifferenceConclusion.of_conjugate_target`: let `s` be a rational point of `G` such that
  `q ≫ Int(s)` and `iV ≫ q ≫ Int(s)` are closed immersions, let `iV` be a geometric unipotent
  radical, and let `K` have Iwasawa coverage for `P`, for `Q` and for `q ≫ Int(s)` (written
  `s Q s⁻¹` below). Assume three compatibilities:
  1. for every `λ`, the Eisenstein series `E(φ, λ)` is left invariant under `G(F)`;
  2. for every `λ` and `g`, the operator for the target `s Q s⁻¹` and the representative `s w`
     at `s g` is `m_{sQs⁻¹}(s)^{-wλ}` times the operator for `Q` and `w` at `g`;
  3. `m_{sQs⁻¹}(s g)^{μ} = m_Q(g)^{μ} m_{sQs⁻¹}(s)^{μ}` for every parameter `μ` of `Q` and
     every `g`.

  Then `DifferenceConclusion` for the target `q ≫ Int(s)` and the representative `s w` implies
  `DifferenceConclusion` for `q` and `w`. The three compatibilities are hypotheses of this
  theorem; nothing in this module proves them.

## Proof of the transport

Let `t₁`, `f`, `root` and `R` be given by the hypothesis for `s Q s⁻¹`. The proof uses the point
`s⁻¹ t₁ s`, the same `f`, the same root functions and the same `R`, so the first two clauses are
unchanged. Fix an `R`-regular `λ` and write `κ = m_{sQs⁻¹}(s)^{-wλ}`, which is nonzero as an
exponential; the parameter `weylParameter l c π' λ` is the same expression for both targets.

By hypothesis 2, `M(w, λ)φ(g) = κ⁻¹ M_{sQs⁻¹}(s w, λ)φ(s g)`, and
`IsTranslationPolynomialSolution.of_left_mul` (module `TranslationTransfer`) transfers the
annihilation by `f` from `t₁` to `s⁻¹ t₁ s`.

For the second function, the group `V` is smooth, connected and unipotent, so the rational
quotient of the image of the closed immersion `iV ≫ q ≫ Int(s)` is compact
(`AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent`). By
`subgroupConstantTerm_comp_innerIso` (module `ConstantTermConjugation`) and hypothesis 1, the
constant term of `E(φ, λ)` along `iV ≫ q ≫ Int(s)` at `s g` is its constant term along `iV ≫ q`
at `g`; `subgroupConstantTerm_eq_of_range_eq` accounts for the two ways of bracketing the
composite. With hypotheses 2 and 3 this gives
`m_Q^{-wλ}(g) C_Q E(φ, λ)(g) - M(w, λ)φ(g) = κ⁻¹ (m_{sQs⁻¹}^{-wλ} C_{sQs⁻¹} E(φ, λ) - M_{sQs⁻¹}(s w, λ)φ)(s g)`,
and `IsTranslationPolynomialSolution.of_left_mul` applies again.
