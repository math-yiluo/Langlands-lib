# Approximation of Eisenstein series by their weak constant terms on cones: proof

Module `Langlands.Global.AdelicEisensteinWeakConstantTermApproximationProof`, namespace
`Langlands.Global`.

`Langlands.Global.eisensteinWeakConstantTermApproximation` proves
`Langlands.Global.EisensteinWeakConstantTermApproximationStatement` with no hypothesis beyond
those of the statement. The file states no new proposition.

## Statement

For `φ ∈ A^2_P`, a pointwise meromorphic continuation `(E, D)` of `E(φ, λ)` with
`D ⊇ i𝔞_P^*`, real linear coordinates `e`, a compact set `C` of coordinates, an algebraic
Siegel setup with `K` Iwasawa for its standard minimal parabolic, a proper subset `J` of the
simple roots with `K` Iwasawa for `Q = Q_J`, `δ > 0`, a threshold `t` and a compact
`Ω ⊆ G(𝔸)`, there are `ε > 0`, `m`, `B` and, for `q < k`, smooth `c_q`, surjective real
linear maps `L_q : V_q → X^*(Q) ⊗ ℝ` and functions `Φ_q`, continuous in `x`, with
`Φ_q(x + v, g) = m_Q(g)^{i L_q(v)} Φ_q(x, g)` for `v ∈ V_q`, such that

```text
‖Φ_q(x, z b ω)‖ ≤ B δ(b)^{1/2} σ(z b ω)^m,
‖E(i e(x))(z b ω) − ∑_q c_q(x) Φ_q(x, z b ω)‖ ≤ B δ(b)^{1/2} e^{−ε R}
```

for `x ∈ C`, `z ∈ A_G`, `b` in the weak simple-root chamber `|β(b)| ≥ t`, `ω ∈ Ω`, and every
real `R` with `|log |β(b)|| ≤ R` for every simple root `β` and `δ R ≤ log |α(b)|` for every
`α ∉ J`. Here `δ(b) = siegelModulus(b)` and `σ = adelicLogHeight`. The statement asserts the
existence of such a decomposition; it does not identify `∑_q c_q Φ_q` with the weak constant
term of Delorme's (4.3).
[Statement](AdelicEisensteinWeakConstantTermApproximationStatement.md)

## Proof

The theorem is

```text
eisensteinWeakConstantTermApproximationReduction eisensteinConstantTermDecay
  eisensteinConstantTermWeakApproximation
```

### The reduction

`eisensteinWeakConstantTermApproximationReduction`
(`AdelicEisensteinWeakConstantTermApproximationReduction`) proves
`EisensteinConstantTermDecayStatement → EisensteinConstantTermWeakApproximationStatement →
EisensteinWeakConstantTermApproximationStatement`. It splits

```text
E − ∑_q c_q Φ_q = (E − E_Q) + (E_Q − ∑_q c_q Φ_q)
```

on the cones, where `E_Q` is the constant term along the unipotent radical of `Q`. The
functions `c_q`, `V_q`, `L_q`, `Φ_q`, the exponent `m` and the bound on `Φ_q` are those of the
weak approximation of `E_Q`, whose rate and constant are `ε₂` and `B₂`. The ordinary
constant-term decay, applied with `k = 1` at `s = δ R` (allowed by the cone condition
`δ R ≤ log |α(b)|`), gives `B₁ δ(b)^{1/2} (1 + R)^{m₁} e^{−δ R}`. Absorbing `(1 + R)^{m₁}`
into half of the exponential, `(1 + R)^{m₁} e^{−(δ/2) R} ≤ K₀` for `R ≥ 0`, yields the rate
`ε = min(ε₂, δ/2)` and the constant `B = max(B₁, 0) max(K₀, 0) + max(B₂, 0)`. The condition
`R ≥ 0` holds because `J ≠ Δ` gives a simple root `β` with `|log |β(b)|| ≤ R`.
[Reduction](AdelicEisensteinWeakConstantTermApproximationReduction.md)

### The two inputs

- `eisensteinConstantTermDecay` (`AdelicEisensteinConstantTermDecayProof`) proves
  `EisensteinConstantTermDecayStatement`: there is `m₁` such that for every threshold `t`,
  compact `Ω` and `k` one constant gives
  `‖E(i e(x))(z b ω) − E(i e(x))_Q(z b ω)‖ ≤ B₁ δ(b)^{1/2} (1 + R)^{m₁} e^{−k s}` whenever
  `|log |β(b)|| ≤ R` for every simple root `β` and `s ≤ log |α(b)|` for every `α ∉ J`
  (Delorme 2023, Lemma 3.1).
  [Decay](AdelicEisensteinConstantTermDecayProof.md)
- `eisensteinConstantTermWeakApproximation`
  (`AdelicEisensteinConstantTermWeakApproximationProof`) proves
  `EisensteinConstantTermWeakApproximationStatement`: the conclusion of the statement above
  with the constant term `E_Q` (`subgroupConstantTerm` along `Standard.unipotentHom i ν J`) in
  place of `E`, at a rate `ε₂ > 0`.
  [Weak approximation](AdelicEisensteinConstantTermWeakApproximationProof.md)

## Sources

P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023) 109107, registered
as `delorme-2023-spectral-theorem-langlands` (published PDF numbering): Lemma 3.1 (pp. 10–11);
the weak constant term (4.3) (§4.1, p. 16); Lemmas 5.1–5.3 (§5.1, pp. 18–20). The proof of
Lemma 5.1 (pp. 18–19) bounds `φ_Q − φ^w_Q`, uses Lemma 3.1 for `φ − φ_Q` and concludes "by
addition"; Lemma 5.3 (pp. 19–20) is the analogue for Eisenstein series. The reduction carries
out this addition for the Eisenstein series on the cones of the statement.
