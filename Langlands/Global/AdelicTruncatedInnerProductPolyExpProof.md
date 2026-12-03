# Lapid's formula (11) on `G(F) \ G(𝔸)¹`

Module `Langlands.Global.AdelicTruncatedInnerProductPolyExpProof`, namespace `Langlands.Global`. It
proves the proposition `TruncatedInnerProductPolyExpStatement` of the module
`Langlands.Global.AdelicTruncatedInnerProductPolyExpStatement` as the theorem

- `truncatedInnerProductPolyExp : TruncatedInnerProductPolyExpStatement`,

at exactly that type, with every hypothesis of the statement. The axioms used are `propext`,
`Classical.choice` and `Quot.sound`.
[Statement](AdelicTruncatedInnerProductPolyExpStatement.md)

## The result

Fix a Haar measure `μ₁` on `G(𝔸)¹`. There is a threshold `c₀` and, for all bounds `b` and `n`, a
degree budget `l` with the following property. Let `φ`, `ψ` be automorphic forms on
`G(F) \ G(𝔸)` whose constant terms along every standard parabolic `R` are given sums of at most `b`
functions with polynomial orbits along `A_R` of degree at most `n`. Then there is `P ∈ PE_{≤ l}(A)`,
with `A` the forms `truncatedInnerProductExponent` of the exponents of these decompositions, such
that

`∫_{G(F) \ G(𝔸)¹} Λ^T φ(x) · conj(Λ^T ψ(x)) dx = P(T)`

for every `T` with `c₀ < α(T)` for all simple roots `α`, the integral being taken for the quotient
measure of `μ₁`. This is Lapid's formula (11) (2011, p.321).

## Imports

- `Langlands.Global.AdelicTruncatedInnerProductPolyExpReduction`, for the implication
  `truncatedInnerProductPolyExp_of_relative : RelativeTruncatedInnerProductPolyExpStatement →
  TruncatedInnerProductPolyExpStatement`;
- `Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpProof`, for
  `relativeTruncatedInnerProductPolyExp : RelativeTruncatedInnerProductPolyExpStatement`, formula
  (11) on the Levi quotients `M_Q(F) \ M_Q(𝔸)¹` for the relative truncations `Λ^{T,Q}`, with one
  threshold and one budget for all standard `Q`, all points `g ∈ G(𝔸)` and all Haar measures on
  `M_Q(𝔸)¹`.

## Proof

The theorem is the term

`truncatedInnerProductPolyExp_of_relative relativeTruncatedInnerProductPolyExp`.

The implication is proved in the module `Langlands.Global.AdelicTruncatedInnerProductPolyExpReduction`
(see its Markdown page). It applies the relative statement to `Q = G` and `g = 1`:

1. For the full standard index, the Levi embedding `M_G → G` is an isomorphism
   (`StandardParabolicFamily.isIso_leviEmbedding_of_eq_top`). It induces an isomorphism
   `M_G(𝔸)¹ ≅ G(𝔸)¹` mapping the rational norm-one points onto each other, hence a measure
   preserving equivalence of the quotients for the Haar measure on `M_G(𝔸)¹` pulled back from `μ₁`.
2. For `Q = G` the relative truncation is Arthur's truncation, `Λ^{T,G} φ = Λ^T φ`
   (`ArthurTruncation.relativeTruncation_simpleFinset`, module
   `Langlands.Global.ArthurRelativeTruncationFull`), and on `G(𝔸)¹` the truncation `normOneTruncation`
   of the restriction of a form agrees with `Λ^T` of the form.
3. With all simple roots in `Q`, the exponent forms `relativeTruncatedInnerProductExponent` of the
   relative statement are the forms `truncatedInnerProductExponent` of the absolute one, so the
   threshold `c₀`, the budget `l` and the function `P` of the relative statement serve.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
  Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (PDF page = printed page + 9): §2,
  p.312, the truncation operator; §4, pp.315–316, the classes `PE_{≤ l}(A)`; formula (11), p.321,
  for which Lapid refers to Lapid–Rogawski, Proposition 8.4.1.
- J. Arthur, *An introduction to the trace formula*, in: Harmonic Analysis, the Trace Formula, and
  Shimura Varieties, Clay Math. Proc. 4 (2005), registered as
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` (PDF page = printed page + 12), §13: the
  truncation `Λ^T` of (13.1), p.68; the partial truncation `Λ^{T,P_1}`, p.73, which is `Λ^T` for
  `P_1 = G`.

The earlier steps of the chain (the rapid decay of relatively truncated forms, the integrability and
polynomial exponential form of the terms of Arthur's `Γ'` expansion, the linear pairing and the
projection property on the Levi quotients) and their sources are described in the Markdown page of
`Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpProof` and the pages it links to
through its imports.
