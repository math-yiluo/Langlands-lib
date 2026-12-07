# Exchanging the factors of a product through a three-block multiplicity condition

Module `Langlands.Covering.KazhdanPatterson.KPProductTripleExchange`.

## Mathematical origin

Lapid and Mínguez (*On parabolic induction on inner forms of the general linear group over a
non-archimedean local field*, Selecta Math. 2016, Appendix A, Lemma A.7) prove the
irreducibility of \(Z(\Delta_1)\times Z(\Delta_2)\) for unlinked segments by induction. In the
induction step they write \(Z(A)\hookrightarrow \rho\times Z({}^-A)\) for the first member
\(\rho\) of \(A\). They then show that \(Z(A)\times Z(B)\) and \(Z(B)\times Z(A)\) both embed in
\(\rho\times Z({}^-A)\times Z(B)\) and are quotients of the reversed product, and that
\(\rho\otimes Z({}^-A)\otimes Z(B)\) has multiplicity one in the corresponding Jacquet module.
Kaplan, Lapid and Zou (*Classification of irreducible representations of metaplectic covers of
the general linear group over a non-archimedean local field*, Represent. Theory 27 (2023),
Proposition 7.4, p. 1083) use the same argument for the covers. Their Corollary 5.5 (p. 1070)
is the irreducibility criterion: a nonzero subrepresentation of \(\mathrm{Ind}(\tau)\) that is
a quotient of the reversed induction is irreducible when \(\tau\) has multiplicity one in the
Jacquet module of \(\mathrm{Ind}(\tau)\).

The Library's `KPProductCalculus.exchange` (module `KPProductExchangeStep`) formalizes this step
with a two-block multiplicity hypothesis for \((\rho, Z({}^-A)\times Z(B))\). This module proves
the same conclusion from the three-block multiplicity hypothesis used by Lapid and Mínguez. That
hypothesis holds in configurations where the two-block one is not available, for instance when
\(\rho\) is weakly equivalent to a member of \(B\) (module `KPTripleSupportMatrix`).

Products are taken in the sense of `IsKPInducedProduct`, for a family of cocycles with
`KPProductCalculus`. `𝓡 s` denotes the genuine smooth representations of the cover
`(K s).pointwiseMul (determinantTwist H c)` of \(\mathrm{GL}_s(F)\).

## Statements

### `GeneralLinear.BlockShape.ofTriple_reverse`

For positive `a, b, c` with `a + b + c = n` and `c + b + a = n`,
`(BlockShape.ofTriple a b c ha hb hc h).reverse = BlockShape.ofTriple c b a hc hb ha h'`.

### `blockTripleFamily_rev_heq`

For any `T : ℕ → Sort _` and `x : T a`, `y : T b`, `z : T d`, the family
`blockTripleFamily hd hb ha h' z y x` is heterogeneously equal to the function
`i ↦ blockTripleFamily ha hb hd h x y z i.rev` on the blocks of the reversed shape
`(BlockShape.ofTriple a b d ha hb hd h).reverse`.

### `KPProductIrreducibilityCriterionFor.triple`

Corollary 5.5 for three irreducible factors. Assume
`KPProductIrreducibilityCriterionFor hn hA K H c D ε`. Let `x : 𝓡 a`, `y : 𝓡 b`, `z : 𝓡 d` be
irreducible, with `a + b + d = N`. Let `P` be a product of `(x, y, z)` along
`BlockShape.ofTriple a b d` at `ω` and `Q` a product of `(z, y, x)` along
`BlockShape.ofTriple d b a` at `ω`. Suppose that every metaplectic tensor product of `(x, y, z)`
for `ω` occurs with multiplicity one in the Jacquet module of its induction
(`IsKPProductJacquetMultiplicityOne`). If `π : 𝓡 N` is nontrivial, of finite length, a
subrepresentation of `P` and a quotient of `Q`, then `π` is irreducible.

### `KPProductCalculus.exchangeTriple`

The hypotheses are those of `KPProductCalculus.exchange`, except for the multiplicity
hypothesis:

* `ρ : 𝓡 p`, `Y : 𝓡 q`, `π₂ : 𝓡 t`, `π₁ : 𝓡 s₁`, `W : 𝓡 s₂`, `X : 𝓡 s₃` are irreducible, with
  `s₁ = p + q`, `s₂ = p + t`, `s₃ = q + t`, `N = s₁ + t` (each sum given in both orders);
* `I₁` is a product of `(ρ, Y)` and `I₁'` a product of `(Y, ρ)` (at any central characters),
  with `π₁` a subrepresentation of `I₁` and a quotient of `I₁'`;
* `W` is a product of `(ρ, π₂)` and of `(π₂, ρ)` at one character, and `X` is a product of
  `(Y, π₂)` and of `(π₂, Y)` at one character;
* `P₁₂` and `P₂₁` are products of `(π₁, π₂)` and `(π₂, π₁)` at one character `ω`;
* every metaplectic tensor product of `(ρ, Y, π₂)` for `ω` occurs with multiplicity one in the
  Jacquet module of its induction along `BlockShape.ofTriple p q t`.

Then `P₁₂` and `P₂₁` are irreducible and `P₁₂ ≅ P₂₁`.

## Proofs

`BlockShape.ofTriple_reverse`: both shapes have three blocks, and the sizes agree block by block
(`BlockShape.ext_of_size`, `fin_cases`), as in the Library's `BlockShape.ofPair_reverse`.

`blockTripleFamily_rev_heq`: the domains agree definitionally, and for each of the three blocks
both sides reduce to the same factor (`Function.hfunext`, `fin_cases`), as in the Library's
`blockPairFamily_rev_heq`.

`KPProductIrreducibilityCriterionFor.triple` follows the Library's
`KPProductIrreducibilityCriterionFor.pair`. Unfold `P` to a tensor product `τ` with
`Ind τ ≅ P`. Transport `Q` along `BlockShape.ofTriple_reverse` and `blockTripleFamily_rev_heq`
(`IsKPInducedProduct.of_shape_eq`) to a product of the reversed family on the reversed shape, and
unfold it to `τ'` with `Ind τ' ≅ Q`. Then apply the criterion to the shape `(a, b, d)`. The
factors are irreducible by `blockTripleFamily_isIrreducible`.

`KPProductCalculus.exchangeTriple` repeats the proof of `KPProductCalculus.exchange` up to its
last step:

1. As there, the central characters give products at `ω`: the six triple products
   `Q₁, …, Q₆` of `(ρ, Y, π₂)`, `(Y, ρ, π₂)`, `(Y, π₂, ρ)`, `(π₂, ρ, Y)`, `(ρ, π₂, Y)` and
   `(π₂, Y, ρ)`, and the pair products `R = ρ × X`, `R' = X × ρ`, `Y × W` and `W × Y`.
   Induction in stages (`hcalc.assoc.leftTriple`, `hcalc.assoc.rightTriple`) gives
   `P₁₂ ⊂ Q₁`, `Q₂ ↠ P₁₂`, `P₂₁ ⊂ Q₄`, `Q₆ ↠ P₂₁`. It also gives the isomorphisms
   `Q₂ ≅ Y × W ≅ Q₃ ≅ R' ≅ Q₆` and `Q₄ ≅ W × Y ≅ Q₅ ≅ R ≅ Q₁`.
2. Hence `P₁₂` and `P₂₁` are subrepresentations of `Q₁` and quotients of `Q₆`.
3. `KPProductIrreducibilityCriterionFor.triple` (the `criterion` field of `KPProductCalculus`)
   with the three-block multiplicity hypothesis makes both irreducible. They are nontrivial and
   of finite length as products (`IsKPInducedProduct.nontrivial`, `.hasFiniteLength`).
4. Unfold `Q₁` to a tensor product `τ` with `Ind τ ≅ Q₁`. By
   `kpNormalizedInduction_socle_of_jacquetMultiplicityOne`, the multiplicity of `τ` makes
   every irreducible subrepresentation of `Ind τ` isomorphic to its socle. So `P₁₂` and `P₂₁`
   are isomorphic to the same representation, hence to each other.
