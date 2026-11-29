# The difference operator of one summand

This module combines the analysis of one summand of the constant-term formula (J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer. Math. Soc. 37 (2024), (6.17)) with the
finiteness of constant terms under the positive split component.

Setting: `G` is affine over a number field `F` and locally of finite type; `p : P → G` is a closed
immersion with `P` affine; `iU : U → P`, `l : M → P`, `q : Q → G`, `iV : V → Q`, `l' : M' → Q` are
homomorphisms with `iV ≫ q` a closed immersion; `i : T → G` is a homomorphism from a commutative
group scheme; `K` is a subgroup of `G(𝔸)`; and `S` is a term of
`ConstantTermSummand p iU q iV l' i K` (module `Family`), with representative `w`, groups `P'`,
`U'`, `Q'`, `V'`, `M₁`, `M₁'`, homomorphisms `f`, `iU'`, `g'`, `iV'`, `l₁`, `l₁'`, `c` and
factorizations `τ`, `τ'`. Write `C φ = subgroupConstantTerm F (iU' ≫ f ≫ p) φ` for the constant
term along the radical of `P'`.

- `ConstantTermSummand.constantTerm_properties`: let `l` be a rational Levi subgroup of `P` and
  `iU` a geometric unipotent radical. If `φ` is continuous and left invariant under
  `parabolicQuotientSubgroup F p iU l` (the subgroup `U(𝔸)M(F)`), then `C φ` is continuous and
  left invariant under `parabolicUnipotentImage F (f ≫ p) iU'`, the image of `U'(𝔸)`. Of the
  setting, this statement uses only that `G` is an affine scheme locally of finite type over `F`.
- `ConstantTermSummand.exists_annihilation`. Assume
  `ConstantTermSplitComponentFinitenessStatement`. Hypotheses: `G` is connected reductive; `p` is
  a parabolic subgroup, `iU` a geometric unipotent radical and `l` a rational Levi subgroup; `i`
  is a maximal split torus; the multiplication `M' × V → Q` is an isomorphism and the image of
  `iV` is normal in `Q`; `K` is a maximal compact subgroup; `rho` is a matrix representation that
  is a closed subgroup; `φ` is automorphic on `U(𝔸)M(F) \ G(𝔸)` for the infinite part of `K`;
  `τt ∈ PositiveRealTorus.intrinsicSubgroup F T`; and `t = i(τt)` commutes with the image of every
  point of `M'(𝔸)` under `l' ≫ q`. Let `x ∈ P'(𝔸)` be the image under `l₁` of `c(τ'(τt))`.

  Conclusion: there are a polynomial `D` and a constant `κ` with `D ≠ 0`, `D(0) ≠ 0`, `κ ≠ 0`
  such that for every parameter `λ'` of `P'`, every function `χ` and every `h ≠ 0` with
  `χ(tᵏ g) = hᵏ χ(g)` for all `k ∈ ℕ` and `g`: if the intertwining integrand of `C φ` for the
  summand at `λ'` is integrable at every `g`, and the intertwining integrals `I(γ_c g)` of `C φ`
  at `λ'` are summable over `c ∈ RelativeRationalCosets F (g' ≫ q) q` for every `g`, then the
  product `∏_r (X - κ x^{λ'} h r)` over the multiset of roots `r` of `D`, evaluated at the left
  translation by `t`, annihilates `g ↦ χ(g) ∑'_c I(γ_c g)`.

## Convention on automorphy

In this page, "`φ` is automorphic on `U(𝔸)M(F) \ G(𝔸)` for the infinite part of `K`" abbreviates
`IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F p iU l)
(K.comap (ofInfinite F G).toMonoidHom) rho φ`. Here `hsmooth : SmoothOfRelativeDimension d G.X.hom`
and `hcalc : AdelicDifferentialCommutator F G hsmooth` are the data that definition takes, and they
are explicit arguments of the statements below, as is the matrix representation
`rho : MatrixRepresentation G (Fin N)`.

## Proof

For `constantTerm_properties`: the image of a rational point of `U'` lies in the image of `P(F)`,
hence in `U(𝔸)M(F)` (`map_rational_mem_parabolicQuotientSubgroup`), so `φ` is left invariant under
the rational points of `U'`. The group `U'` is smooth, connected and unipotent, so its rational
quotient is compact (`AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent`).
Continuity is the Library theorem `continuous_subgroupConstantTerm_of_unipotentInvariant`, and
the invariance is `subgroupConstantTerm_mul_of_mem` (module `ConstantTermInvariance`).

For `exists_annihilation`, put `m = τ'(τt) ∈ M₁'(𝔸)`. Since `τ' ≫ l₁' ≫ g' ≫ q = i`, the image of
`m` in `G(𝔸)` is `t`. Since the image of `l₁' ≫ g' ≫ q` is contained in that of `l' ≫ q`, there is
`m₀ ∈ M'(𝔸)` with image `t`. By `IsWeylConjugation.adelic_comp_eq` for the Weyl conjugation of
the summand, the image of `x` in `G(𝔸)` is `w⁻¹ t w`.

- `w⁻¹ t w` lies in `PositiveRealTorus.imageSubgroup F T G i`, because `w⁻¹ ∈ normalizerPoints i`
  (`conj_mem_imageSubgroup_of_isNormalizingPoint`, module `Torus`).
- `w⁻¹ t w` centralizes the image of `M₁(𝔸)`: by `conj_mem_centralizer_of_isWeylConjugation`
  (module `Torus`) it suffices that `t` commutes with the image of `M₁'(𝔸)`, which is contained in
  the image of `M'(𝔸)`.

So the image of `x` lies in `positiveCentralTorusPoints T i (l₁ ≫ f ≫ p)`. The hypothesis
`ConstantTermSplitComponentFinitenessStatement`, applied to `P`, to the parabolic `f ≫ p` with
radical `iU'` and rational Levi `l₁`, to `i` with its factorization `τ`, and to `K`, which has
Iwasawa coverage for `f ≫ p` (`IsIwasawaCompact (f ≫ p) K`: `K` is compact and
`P'(𝔸) K = G(𝔸)`), states that the translates of `C φ` by that subgroup span a
finite-dimensional space. Then `exists_aeval_eq_zero_eval_zero_ne_zero_of_finiteDimensional`
(module `ExponentPolynomial`) gives `D ≠ 0` with `D(0) ≠ 0` annihilating `C φ` under left
translation by the image of `x`, that is, `IsTranslationPolynomialSolution` for that point
(`isTranslationPolynomialSolution_iff`).

By `constantTerm_properties`, `C φ` is continuous and left invariant under `U'(𝔸)`; the
continuity and invariance of `φ` are part of `IsAutomorphicFunctionOn`. The adelic points of the
image of `iV ≫ q` are contained in those of `iV' ≫ g' ≫ q` by the summand. Hence
`exists_aeval_term_eq_zero` (module `TermAnnihilation`), applied to `Q`, `M'`, `V`, to the groups
of the summand, and to the points `m` and `m₀`, gives `κ ≠ 0` and the stated annihilation.
