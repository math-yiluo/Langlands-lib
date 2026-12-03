# The pairing of a relative truncation with an untruncated form is polynomial exponential

Module `Langlands.Global.AdelicRelativeTruncatedLinearPairingPolyExpProof`, namespace
`Langlands.Global`. It proves the proposition `RelativeTruncatedLinearPairingPolyExpStatement` of
the module `Langlands.Global.AdelicRelativeTruncatedLinearPairingPolyExpStatement` as the theorem

- `relativeTruncatedLinearPairingPolyExp : RelativeTruncatedLinearPairingPolyExpStatement`,

at exactly that type, with every hypothesis of the statement. The axioms used are `propext`,
`Classical.choice` and `Quot.sound`.
[Statement](AdelicRelativeTruncatedLinearPairingPolyExpStatement.md)

## The result

There is a threshold `c₀` and, for all bounds `b` (number of summands) and `n` (degrees), a degree
budget `l` with the following property. Let `Q` be a standard parabolic subgroup, `μ_M` a Haar
measure on `M_Q(𝔸)¹`, `φ`, `ψ` automorphic forms on `Q(F) U_Q(𝔸) \ G(𝔸)` whose constant terms
along every standard `R ⊆ Q` are given sums of at most `b` functions with polynomial orbits along
`A_R` of degree at most `n`, and `g ∈ G(𝔸)`. Then there is `P ∈ PE_{≤ l}(A)`, with `A` the forms
`relativeTruncatedInnerProductExponent` of the exponents of these decompositions, such that for
every `T` with `c₀ < α(T)` for all simple roots `α` the function
`m ↦ Λ^{T,Q} φ(ι(m) g) · conj(ψ(ι(m) g))` is integrable on `M_Q(F) \ M_Q(𝔸)¹` and its integral is
`P(T)`. This is the linear form of Lapid's formula (11) (2011, p.321) on the Levi subgroup `M_Q`:
only `φ` is truncated.

## Imports

- `Langlands.Global.AdelicRelativeTruncatedLinearPairingPolyExpReduction`, for the implication
  `relativeTruncatedLinearPairingPolyExp_of_gammaTerm (hgam :
  RelativeTruncationGammaTermPolyExpStatement) (hexp : NestedConstantTermExponentStatement) (hpair :
  NestedExponentPairingStatement) : RelativeTruncatedLinearPairingPolyExpStatement`;
- `Langlands.Global.AdelicRelativeTruncationGammaTermPolyExpProof`, for
  `relativeTruncationGammaTermPolyExp : RelativeTruncationGammaTermPolyExpStatement`: the Levi
  pairing of each term of Arthur's `Γ'` expansion with `ψ` is integrable and polynomial exponential
  in the shift `X`;
- `Langlands.Global.AdelicNestedConstantTermExponentProof`, for
  `nestedConstantTermExponent : NestedConstantTermExponentStatement`: in a decomposition of `φ_R`
  with distinct exponents and nonzero summands, the restriction to `A_{R'}` (`R ⊆ R' ⊆ Q`) of each
  exponent is an exponent of any given decomposition of `φ_{R'}`;
- `Langlands.Global.AdelicNestedExponentPairingProof`, for
  `nestedExponentPairing : NestedExponentPairingStatement`: restriction of parameters from `A_R` to
  `A_{R'}` is compatible with the pairing against `𝔞_{R'}` and with complex conjugation.

## Proof

The theorem is the term

`relativeTruncatedLinearPairingPolyExp_of_gammaTerm relativeTruncationGammaTermPolyExp
nestedConstantTermExponent nestedExponentPairing`.

The implication is proved in the module
`Langlands.Global.AdelicRelativeTruncatedLinearPairingPolyExpReduction` (see its Markdown page). It
keeps the threshold `c₀` of the `Γ'`-term statement and takes the budget `2^{|Δ_0|} l`, with `l` the
budget of the `Γ'`-term statement for `b` and `n`. Its argument, in outline: fix `T₁` beyond `c₀`
(if there is none, the conclusion is vacuous).

1. Arthur's expansion (`ArthurTruncation.relativeTruncation_add_eq_sum_gammaPrime`, module
   `Langlands.Global.ArthurTruncationGammaExpansion`) writes, for every `T` and every point `y`,
   `Λ^{T,Q} φ(y) = ∑_{R ⊆ Q} ∑_{δ ∈ R(F) \ Q(F)} Λ^{T₁,R} φ(δ y) Γ'^Q_R(H_0(δ y) − T₁, T − T₁)`.
2. The decompositions of the constant terms are regrouped by exponent, so that the exponents are
   distinct and the summands nonzero. The `Γ'`-term statement applied to them gives, for each
   `R ⊆ Q`, `P_R ∈ PE_{≤ l}(A_R)` whose value at `X` is the pairing of the `R`-term with `ψ`.
3. `P(T) = ∑_{R ⊆ Q} P_R(T − T₁)` is polynomial exponential with at most `2^{|Δ_0|} l` exponents,
   and integrating the expansion of step 1 against `conj(ψ)` term by term gives integrability and
   the value `P(T)` of the pairing.
4. The exponents of `P_R` are forms `relativeGammaTermExponent SQ SR' R κ κ'`. By
   `nestedConstantTermExponent` the restrictions of `κ`, `κ'` to `A_{R'}` are exponents of the given
   decompositions of `φ_{R'}`, `ψ_{R'}`, and by `nestedExponentPairing` the form equals
   `relativeTruncatedInnerProductExponent SQ R' …` of these restrictions, a required exponent.

The relative truncation `Λ^{T,Q}` carries Arthur's sign `(−1)^{dim 𝔞_R^Q}` on the `R`-term
(Arthur 2005, p.73); Lapid's operator (2011, p.312) uses `(−1)^{dim 𝔞_R^G}`. The two differ by the
constant factor `(−1)^{dim 𝔞_Q^G}`, which changes neither the polynomial exponential property nor
the exponents.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
  Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (PDF page = printed page + 9): §2,
  p.312, the truncation operators; §4, pp.315–316, the classes `PE_{≤ l}(A)`; §5.1, p.318, the
  standing assumption that `T` is sufficiently regular; formula (11), p.321, for which Lapid refers
  to Lapid–Rogawski, Proposition 8.4.1.
- J. Arthur, *The trace formula in invariant form*, Ann. of Math. (2) 114 (1981), 1–74, registered
  as `arthur-1981-trace-formula-invariant-form` (PDF page = printed page). The unnumbered
  shifted-cutoff identity on p. 13 defines `Γ'` by inversion. Equation (2.1) on the same
  page is the alternating-sum formula for `Γ'`. The proof adapts the use of the shifted-cutoff
  identity in the trace-kernel substitution after Lemma 2.2 on p. 16 to write the relative
  truncation at `T₁ + X` in terms of relative truncations at `T₁`.
- J. Arthur, *An introduction to the trace formula*, in: Harmonic Analysis, the Trace Formula, and
  Shimura Varieties, Clay Math. Proc. 4 (2005), registered as
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` (PDF page = printed page + 12), §13,
  p.73: the partial truncation `Λ^{T,P_1}` and its sign.
