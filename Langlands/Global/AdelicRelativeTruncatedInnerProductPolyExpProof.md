# Lapid's formula (11) on the Levi quotients

Module `Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpProof`, namespace
`Langlands.Global`. It proves the proposition `RelativeTruncatedInnerProductPolyExpStatement` of the
module `Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpStatement` as the theorem

- `relativeTruncatedInnerProductPolyExp : RelativeTruncatedInnerProductPolyExpStatement`,

at exactly that type, with every hypothesis of the statement. The axioms used are `propext`,
`Classical.choice` and `Quot.sound`.
[Statement](AdelicRelativeTruncatedInnerProductPolyExpStatement.md)

## The result

There is a threshold `c₀` and, for all bounds `b` and `n`, a degree budget `l` with the following
property. Let `Q` be a standard parabolic subgroup with Levi embedding `ι : M_Q → G`, `μ_M` a Haar
measure on `M_Q(𝔸)¹`, `φ`, `ψ` automorphic forms on `Q(F) U_Q(𝔸) \ G(𝔸)` whose constant terms along
every standard `R ⊆ Q` are given sums of at most `b` functions with polynomial orbits along `A_R` of
degree at most `n`, and `g ∈ G(𝔸)`. Then there is `P ∈ PE_{≤ l}(A)`, with `A` the forms
`relativeTruncatedInnerProductExponent` of the exponents of these decompositions, such that

`∫_{M_Q(F) \ M_Q(𝔸)¹} Λ^{T,Q} φ(ι(m) g) · conj(Λ^{T,Q} ψ(ι(m) g)) dm = P(T)`

for every `T` with `c₀ < α(T)` for all simple roots `α`. This is Lapid's formula (11) (2011, p.321)
for the Levi subgroup `M_Q`, with Arthur's relative truncation `Λ^{T,Q}`.

## Imports

- `Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpStatement`, for the target;
- `Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpReduction`, for the implication
  `relativeTruncatedInnerProductPolyExp_of_linearPairing (hproj :
  RelativeTruncationProjectionPairingStatement) (hlin : RelativeTruncatedLinearPairingPolyExpStatement)
  : RelativeTruncatedInnerProductPolyExpStatement`;
- `Langlands.Global.AdelicRelativeTruncatedLinearPairingPolyExpProof`, for
  `relativeTruncatedLinearPairingPolyExp : RelativeTruncatedLinearPairingPolyExpStatement`: beyond
  a threshold, the pairing of `Λ^{T,Q} φ` with the untruncated `ψ` on `M_Q(F) \ M_Q(𝔸)¹` is
  integrable and polynomial exponential in `T`;
- `Langlands.Global.AdelicRelativeTruncationProjectionPairingProof`, for
  `relativeTruncationProjectionPairing : RelativeTruncationProjectionPairingStatement`: beyond a
  threshold, both pairings `(Λ^{T,Q} φ, Λ^{T,Q} ψ)` and `(Λ^{T,Q} φ, ψ)` on `M_Q(F) \ M_Q(𝔸)¹` are
  integrable and equal, the projection property of the truncation on the Levi quotient.

## Proof

The theorem is the term

`relativeTruncatedInnerProductPolyExp_of_linearPairing relativeTruncationProjectionPairing
relativeTruncatedLinearPairingPolyExp`.

The implication is proved in the module
`Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpReduction` (see its Markdown page). Both
hypotheses are applied to the same data. With `c₁` the threshold of the projection pairing and `c₂`
the threshold of the linear pairing, the threshold is `max c₁ c₂`; the budget `l` and the function
`P` are those of the linear pairing statement. For `T` beyond `max c₁ c₂` the projection identity
rewrites the integral of (11) as the linear pairing, whose value is `P(T)`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
  Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (PDF page = printed page + 9): §2,
  p.312, the truncation operators; §4, pp.315–316, the classes `PE_{≤ l}(A)`; §5.1, p.318, the
  standing assumption that `T` is sufficiently regular and the reduction to the Levi subgroups;
  p.321, formula (11), for which Lapid refers to Lapid–Rogawski, Proposition 8.4.1, and Lemma 5(1),
  which he proves using the fact that `Λ^T` is a projection.
- J. Arthur, *A trace formula for reductive groups II: applications of a truncation operator*,
  Compositio Math. 40 (1980), 87–121, registered as
  `arthur-1980-trace-formula-reductive-groups-II` (PDF page = printed page − 85): Lemma 1.3, stated
  on p.91 and proved on p.92, `(Λ^T φ₁, φ₂) = (φ₁, Λ^T φ₂)` for `φ₁` slowly increasing and `φ₂`
  rapidly decreasing; the remark on p.92 that `Λ^T` extends to an orthogonal projection on
  `L²(G(ℚ) \ G(𝔸)¹)`. The projection identity used here is this property for the Levi subgroups.
- J. Arthur, *An introduction to the trace formula*, in: Harmonic Analysis, the Trace Formula, and
  Shimura Varieties, Clay Math. Proc. 4 (2005), registered as
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` (PDF page = printed page + 12), §13,
  pp.68–73: the truncation `Λ^T` of (13.1), p.68; Proposition 13.1, p.68, `Λ^T` is an orthogonal
  projection (`Λ^T ∘ Λ^T = Λ^T` and `(Λ^T φ₁, φ₂) = (φ₁, Λ^T φ₂)`); the partial truncation
  `Λ^{T,P_1}` with its sign, p.73.
