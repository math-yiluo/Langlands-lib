# Exchanging the factors of a product: the mirrored form

Kaplan, Lapid and Zou prove the irreducibility part of Proposition 7.4 (products of two
segment representations, printed p. 1083) by following Lapid and Mínguez, *On parabolic
induction on inner forms of the general linear group over a non-archimedean local field*
(Selecta Math. 22 (2016)), Appendix A, Lemma A.7. The induction step of that lemma removes one
end of a segment. The module `KPProductExchangeStep` formalizes the step that removes the
beginning `ρν^a` of `[a, b]_ρ`, where `Z([a, b]_ρ)` is a subrepresentation of
`ρν^a × Z([a + 1, b]_ρ)`. This module formalizes the mirrored step that removes the end `ρν^b`,
where `Z([a, b]_ρ)` is a subrepresentation of `Z([a, b - 1]_ρ) × ρν^b` and a quotient of
`ρν^b × Z([a, b - 1]_ρ)`. Let `ρ, Y, π₁, π₂` be irreducible with `π₁ ↪ Y × ρ` and
`ρ × Y ↠ π₁`, and suppose `ρ × π₂` and `Y × π₂` are irreducible and isomorphic to `π₂ × ρ` and
`π₂ × Y`. Then `π₁ × π₂` and `π₂ × π₁` are subrepresentations of `(Y × π₂) × ρ` and quotients of
`ρ × (Y × π₂)`, and if `(Y × π₂) ⊗ ρ` occurs with multiplicity one in the Jacquet module of
`(Y × π₂) × ρ`, the irreducibility criterion of Kaplan, Lapid and Zou, Corollary 5.5 (printed
p. 1070), makes both products irreducible, and they are isomorphic. The statement is an internal
lemma, derived from the cited argument.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`, the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`, `D s` gives it the topology of a
local split extension and `ε` is a faithful character of `rootsOfUnity n F`. In this page
`x × y` with a central character `ω` means a representation `P` with
`IsKPInducedProduct … (BlockShape.ofPair a b …) … (blockPairFamily … x y) ω P` (module
`KPInducedProduct`), and similarly for three factors along `BlockShape.ofTriple` (module
`KPTripleProducts`). `KPProductCalculus hn hA K H c D ε` (module `KPProductExchangeStep`)
collects the facts used to compute with products: induction in stages, induction along one
block, Corollary 5.5 of Kaplan, Lapid and Zou, the skew law and radical of the pairing `H`, the
torus formula for the twisted cocycles, and the comparison of block Levi cocycles with trivial
cochain. `IsKPProductJacquetMultiplicityOne` is the multiplicity-one hypothesis of that
corollary.

## Declarations

- `IsKPCommutingProduct hn hA K H c D ε ha hb h h' x y ω W` (definition), for `x` of rank `a`,
  `y` of rank `b`, `h : a + b = N` and `h' : b + a = N`: `W` is irreducible, a product of
  `(x, y)` at `ω` and a product of `(y, x)` at `ω`. This is the form of the hypotheses on `W`
  and `X` in `KPProductCalculus.exchange` and in `KPProductCalculus.exchangeMirror`, and the
  form in which irreducible products of two segment representations are passed along the
  induction of Lapid and Mínguez, Lemma A.7. It is an internal definition.
- `IsKPCommutingProduct.of_iso hP₁₂ hP₂₁ hirr e`: if `P₁₂` is a product of `(x, y)` and `P₂₁`
  a product of `(y, x)` at the same `ω`, `P₁₂` is irreducible and `e : P₁₂ ≅ P₂₁`, then
  `IsKPCommutingProduct … x y ω P₁₂`. The proof transports `hP₂₁` along `e.symm`
  (`IsKPInducedProduct.of_iso`).
- `KPProductCalculus.exchangeMirror`: let `ρ, Y, π₂` be irreducible of ranks `p, q, t > 0`, let
  `π₁` be irreducible of rank `s₁ = p + q`, a subrepresentation of a product `I₁` of `(Y, ρ)`
  and a quotient of a product `I₁'` of `(ρ, Y)` (at any characters). Let `W` (rank
  `s₂ = p + t`) be irreducible and a product of `(ρ, π₂)` and of `(π₂, ρ)` at the same
  character, and `X` (rank `s₃ = q + t`) irreducible and a product of `(Y, π₂)` and of
  `(π₂, Y)` at the same character. Let `P₁₂` be a product of `(π₁, π₂)` and `P₂₁` a product of
  `(π₂, π₁)`, both at `ω`, and assume `IsKPProductJacquetMultiplicityOne` for `(X, ρ)` along
  `ofPair s₃ p` at `ω`. Then `P₁₂` and `P₂₁` are irreducible and `P₁₂ ≅ P₂₁`. The ranks enter
  through the equations `p + q = s₁ = q + p`, `p + t = s₂ = t + p`, `q + t = s₃ = t + q` and
  `s₁ + t = N = t + s₁`.

## Proofs

`exchangeMirror` follows the proof of `KPProductCalculus.exchange` with the roles of the
subrepresentation and the quotient interchanged. First, `ω` is genuine with scalar values
`v(π₁) v(π₂)` (`pair_scalar` for `P₁₂`), `v(π₁) = v(Y) v(ρ) = v(ρ) v(Y)` because `π₁ ⊂ I₁`, and
likewise `v(W) = v(ρ) v(π₂)` and `v(X) = v(Y) v(π₂)`, where `v` denotes `kpScalarPowerValue`.
Hence products at `ω` exist for all six orderings of `(ρ, Y, π₂)` along three-block shapes and
for `R = ρ × X`, `R' = X × ρ`, `Y × W` and `W × Y` (`exists_triple`, `exists_pair`), and `ρ`,
`Y`, `π₂` are their own one-block products (`exists_oneBlock_self`). Twelve applications of
`KPProductAssociativityFor.leftTriple` and `.rightTriple` give:

1. `P₁₂ ⊂ Y × ρ × π₂` (from `π₁ ⊂ I₁`), and
   `Y × ρ × π₂ ≅ Y × W ≅ Y × π₂ × ρ ≅ X × ρ = R'` (from `W` as a product of `(ρ, π₂)` and of
   `(π₂, ρ)`, then `X` as a product of `(Y, π₂)`), so `P₁₂ ⊂ R'`;
2. `ρ × Y × π₂ ↠ P₁₂` (from `I₁' ↠ π₁`), and `R ≅ ρ × Y × π₂` (from `X ≅ X` as a product of
   `(Y, π₂)`), so `R ↠ P₁₂`;
3. `P₂₁ ⊂ π₂ × Y × ρ` (from `π₁ ⊂ I₁`), and `R' ≅ π₂ × Y × ρ` (from `X` as a product of
   `(π₂, Y)`), so `P₂₁ ⊂ R'`;
4. `π₂ × ρ × Y ↠ P₂₁` (from `I₁' ↠ π₁`), and
   `π₂ × ρ × Y ≅ W × Y ≅ ρ × π₂ × Y ≅ ρ × X = R` (from `W` twice, then `X` as a product of
   `(π₂, Y)`), so `R ↠ P₂₁`.

`P₁₂` and `P₂₁` are nonzero and of finite length (`IsKPInducedProduct.nontrivial`,
`.hasFiniteLength`), so `KPProductIrreducibilityCriterionFor.pair` for `(X, ρ)`, with the
assumed multiplicity one, shows that both are irreducible. Finally
`kpNormalizedInduction_socle_of_jacquetMultiplicityOne`, applied to a tensor witness of `R'` and
the same multiplicity one, says that the induction has a unique irreducible subrepresentation up
to isomorphism; `P₁₂` and `P₂₁` are irreducible subrepresentations of it, so they are
isomorphic, and the isomorphism of underlying smooth representations gives `P₁₂ ≅ P₂₁`.
