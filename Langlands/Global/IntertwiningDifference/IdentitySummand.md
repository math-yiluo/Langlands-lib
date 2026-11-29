# The summand of a Weyl conjugation in the constant-term formula

Setting: `G` is affine over a number field `F` and locally of finite type; `p : P → G` is a closed
immersion with `P` affine; `iU : U → P`, `l : M → P`, `q : Q → G`, `iV : V → Q`, `l' : M' → Q` are
homomorphisms with `V` affine and `iV ≫ q` a closed immersion; `i : T → G` is a homomorphism from a
commutative group scheme; and `K` is a subgroup of `G(𝔸)`.

The data used by the first and third declarations are: `p` and `q` are parabolic subgroups; `iU`
and `iV` are geometric unipotent radicals; `l` is a rational Levi subgroup of `P`; the
multiplication `M' × V → Q` is an isomorphism; `(w, c)` is a Weyl conjugation
`IsWeylConjugation p l q l' w c` with `w ∈ normalizerPoints i`; `K` has Iwasawa coverage for `P`
(`IsIwasawaCompact p K`: `K` is compact and `P(𝔸) K = G(𝔸)`);
and `τ : T → M`, `τ' : T → M'` satisfy `τ ≫ l ≫ p = i` and `τ' ≫ l' ≫ q = i`.

- `ConstantTermSummand.ofWeylConjugation`: for these data, the term of
  `ConstantTermSummand p iU q iV l' i K` (module `Family`) with representative `w`, with
  `P' = P`, `Q' = Q`, `f` and `g'` the identities, radicals `iU` and `iV`, Levi data `l`, `l'`,
  `c`, and factorizations `τ`, `τ'`.
- `subgroupConstantTerm_eq_self`: let `H` be affine and `j : H → G` a closed immersion whose
  rational quotient `H(F) \ H(𝔸)` is compact. If `f(v g) = f(g)` for every `v` in the adelic points
  of the image of `j` and every `g`, then `subgroupConstantTerm F j f = f`. Of the setting, this
  statement uses only that `G` is an affine scheme locally of finite type over `F`.
- `ConstantTermSummand.ofWeylConjugation_term_eq`: for the data above, let `φ` be left invariant
  under `parabolicQuotientSubgroup F p iU l`, the subgroup `U(𝔸)M(F)`. For every parameter `λ` of
  `P` and every `g`, the term of the summand `S = ofWeylConjugation` in the constant-term formula,
  namely the sum over `c ∈ RelativeRationalCosets F (𝟙 Q ≫ q) q` of the intertwining integral of
  `subgroupConstantTerm F (iU ≫ 𝟙 P ≫ p) φ` at the restricted parameter `parameterRestrict (𝟙 P) λ`
  and the point `γ_c g`, equals the intertwining integral
  `hK.intertwiningIntegral iU (iV ≫ q) w φ λ g`. This is the Library integral
  `∫ φ_λ(w⁻¹ v g) dv` over `(V(F) ∩ wU(𝔸)w⁻¹) \ V(𝔸)`, its form of `[M(w, λ)φ]_{wλ}(g)` in
  J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), §2.2, p. 191. It is not yet `M(w, λ)φ(g)`: the Library operator
  `IsIwasawaCompact.intertwiningOperator` is this integral multiplied by the height power
  `m_Q(g)^{-wλ}`. No declaration of this module applies that factor; it enters in the module
  `StandardCase`.

## Proof

In `ofWeylConjugation` the geometric-lemma datum is
`IsWeylConjugation.isGeometricLemmaDatum_id` (module `IdentityDatum`); `U` is affine and `iU ≫ p`
is a closed immersion because a geometric unipotent radical is a closed subgroup; `V` is affine by
the standing assumption, and its structure morphism is affine and locally of finite type because
`iV ≫ q` is a closed immersion into `G`; the remaining fields are the hypotheses, up to
composition with identities.

For `subgroupConstantTerm_eq_self`, the integrand of the constant term at `g` is constantly
`f(g)`, and the normalized measure on the compact quotient is a probability measure
(`normalizedRationalQuotientHaarMeasure_isProbabilityMeasure`).

For `ofWeylConjugation_term_eq`: the group `U` is smooth, connected and unipotent, so the rational
quotient of the image of `iU ≫ p` is compact
(`AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent`), and `φ` is left invariant
under `U(𝔸)`; hence `subgroupConstantTerm_eq_self` identifies the constant term of `φ` along
`iU ≫ p` with `φ`, and `subgroupConstantTerm_eq_of_range_eq` removes the identity `𝟙 P` from the
composite. The twist at the restricted parameter is the twist at `λ`
(`IsIwasawaCompact.parameterTwist_restrict_of_comp_eq`), and
`IsIwasawaCompact.intertwiningIntegral_eq_of_range_eq_of_twist` identifies the intertwining
integral of the summand with `hK.intertwiningIntegral iU (iV ≫ q) w φ λ` at every point. The
coset space `RelativeRationalCosets F (𝟙 Q ≫ q) q` has exactly one element, so the sum is the
value at `γ g` for the chosen representative `γ ∈ rationalImage F q` of that element, and
`IsIwasawaCompact.intertwiningIntegral_rational_mul` (module `IdentityTerm`) removes `γ`.
