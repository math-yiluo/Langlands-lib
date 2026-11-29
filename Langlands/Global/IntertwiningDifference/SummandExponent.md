# The roots of the difference operator of one summand as exponentials

The setting is that of the module `SummandAnalysis`: `G` is affine over a number field `F` and
locally of finite type, `p : P → G` is a closed immersion with `P` affine, `iV ≫ q` is a closed
immersion, `i : T → G` is a homomorphism from a commutative group scheme, and `S` is a term of
`ConstantTermSummand p iU q iV l' i K` (module `Family`) with representative `w`.

- `ConstantTermSummand.term S φ λ g`: the sum over `c ∈ RelativeRationalCosets F (g' ≫ q) q` of
  the intertwining integral of the summand, applied to the constant term
  `subgroupConstantTerm F (iU' ≫ f ≫ p) φ` at the restricted parameter `parameterRestrict f λ`
  and the point `γ_c g`. This is the form in which the summand of `w` in the constant-term formula
  (J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), (6.17), p. 208) appears in `EisensteinConstantTermStatement`. Of the
  setting, this definition assumes only that `G` is an affine scheme locally of finite type over
  `F`.
- `ConstantTermSummand.torusPoint S τt`: for an adelic point `τt` of `T`, the point
  `f(l₁(c(τ'(τt))))` of `P(𝔸)`, where `τ'`, `c`, `l₁`, `f` are those of the summand.
- `ConstantTermSummand.map_torusPoint`: the image of `S.torusPoint τt` in `G(𝔸)` is
  `w⁻¹ i(τt) w`. The definition `torusPoint` and this identity assume none of the affineness,
  finite-type or closed-immersion conditions of the setting.
- `ConstantTermSummand.exists_annihilation_exp`. Assume
  `ConstantTermSplitComponentFinitenessStatement` and the hypotheses of
  `ConstantTermSummand.exists_annihilation` (module `SummandAnalysis`): `G` connected reductive;
  `p` a parabolic subgroup, `iU` a geometric unipotent radical, `l` a rational Levi subgroup; `i`
  a maximal split torus; `M' × V → Q` an isomorphism with the image of `iV` normal; `K` a maximal
  compact subgroup; `rho` a closed matrix representation; `φ` automorphic on `U(𝔸)M(F) \ G(𝔸)`
  for the infinite part of `K`; `τt` in `PositiveRealTorus.intrinsicSubgroup F T` with `t = i(τt)`
  commuting with the image of `M'(𝔸)`. In addition: `Q` is affine and `q` is a closed immersion;
  `K` has Iwasawa coverage for `Q` (`IsIwasawaCompact q K`: `K` is compact and
  `Q(𝔸) K = G(𝔸)`); `c : M' → M` is a homomorphism; `π' : Q → M'` satisfies `l' ≫ π' = 𝟙`; and
  `τ' : T → M'` satisfies `τ' ≫ l' ≫ q = i`. Put `y₀ = l(c(τ'(τt))) ∈ P(𝔸)`, formed with these
  `c` and `τ'` and not with those of the summand, and `x = S.torusPoint τt`.

  Conclusion: there are `D` and `κ` with `D ≠ 0`, `D(0) ≠ 0`, `κ ≠ 0` such that for every
  parameter `λ` of `P` for which the intertwining integrand of the summand at the restricted
  parameter is integrable at every `g` and its coset series is summable at every `g`, the product
  `∏_r (X - κ exp(⟨H(x) - H(y₀), λ⟩) r)` over the multiset of roots `r` of `D`, evaluated at the
  left translation by `t`, annihilates `g ↦ m_Q(g)^{-wλ} · S.term φ λ g`. Here
  `H = characterLog F P`, the pairing is `complexParameterEval`, `wλ = weylParameter l c π' λ` and
  `m_Q^{μ} = hK'.heightPower μ`.

The exponent `⟨H(x) - H(y₀), λ⟩` is linear in `λ`. In Bernstein–Lapid §8.5, p. 224, the term of
`w'` lies in `𝒜_Q(w'(μ_{P_{w'}} + λ))`, and the difference operator is formed with the exponents
`w'(μ_{P_{w'}} + λ) - wλ`. The factor `exp⟨H(x) - H(y₀), λ⟩` plays the role of `a^{w'λ - wλ}`:
the point `x` has image `w'⁻¹ t w'` in `G(𝔸)`, with `w'` the representative of the summand, and
when `(w, c)` is a Weyl conjugation `IsWeylConjugation p l q l' w c`, as in the application in the
module `StandardCase`, the point `y₀` has image `w⁻¹ t w`.

## Convention on automorphy

In this page, "`φ` is automorphic on `U(𝔸)M(F) \ G(𝔸)` for the infinite part of `K`" abbreviates
`IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F p iU l)
(K.comap (ofInfinite F G).toMonoidHom) rho φ`. Here `hsmooth : SmoothOfRelativeDimension d G.X.hom`
and `hcalc : AdelicDifferentialCommutator F G hsmooth` are the data that definition takes, and they
are explicit arguments of the statements below, as is the matrix representation
`rho : MatrixRepresentation G (Fin N)`.

## Proof

`map_torusPoint` follows from `τ' ≫ l₁' ≫ g' ≫ q = i` and `IsWeylConjugation.adelic_comp_eq` for
the Weyl conjugation of the summand.

For `exists_annihilation_exp`, let `D` and `κ` be given by
`ConstantTermSummand.exists_annihilation` (module `SummandAnalysis`). Let `tQ = l'(τ'(τt))`, with
the hypothesis `τ'`, a point of `Q(𝔸)` with image `t`, and `h = tQ^{-wλ}` (`parameterPower`), which is nonzero. By
`IsIwasawaCompact.heightPower_map_mul`, `m_Q(tᵏ g)^{-wλ} = hᵏ m_Q(g)^{-wλ}` for all `k`, by
induction on `k`. Applying `exists_annihilation` at the parameter `parameterRestrict f λ` with
`χ = m_Q^{-wλ}` gives the annihilator with root factors `κ x'^{λ|P'} h r`, where `x'` is the point
of `P'(𝔸)` with `f(x') = x`. Finally `x'^{λ|P'} = x^λ = exp⟨H(x), λ⟩`
(`parameterPower_parameterRestrict`), and `h = y₀^{-λ} = exp(-⟨H(y₀), λ⟩)` by
`weylParameter_power` and `l' ≫ π' = 𝟙`, so the root factors are
`κ exp(⟨H(x) - H(y₀), λ⟩) r`.
