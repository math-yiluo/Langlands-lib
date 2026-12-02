# Comparison of compact-support Euler characteristics by conjugation of traces

`CompactEulerCharacteristicTraceConjugationStatement` concerns two bounded constructible
`ℚ̄_ℓ`-complexes `F` and `G` on a separated scheme `X` of finite type over a finite field `k`,
with `ℓ ≠ char k`. Write `t_F(n,x)` and `t_G(n,x)` for the trace functions of their Weil
realizations at `x ∈ X(k_n)`, where `k_n` is the extension of `k` of degree `n`. Suppose there
are two embeddings `ι, κ : A → ℚ̄_ℓ` of a field of characteristic zero and a family
`t(n,x) ∈ A` such that `t_F(n,x) = ι(t(n,x))` and `t_G(n,x) = κ(t(n,x))` for every `n > 0` and
`x ∈ X(k_n)`. Then `compactEulerCharacteristic k ℓ X F` equals
`compactEulerCharacteristic k ℓ X G`. These are the alternating sums of dimensions of compactly
supported cohomology on the geometric fibre. The embeddings are ring homomorphisms of fields.

## Proof

The theorem `compactEulerCharacteristicTraceConjugation` uses the arithmetic trace formula
`WeilComplex.finsum_trace_compactlySupportedCohomology_eq` from weil-conjectures. For a complex
`M`, let `H^i_M = H_c^i(X_k̄, M)` and let `Φ_i` be its Frobenius automorphism. The trace formula
identifies the sum `∑ᵢ (-1)^i tr(Φ_i^n | H^i_M)` for `n > 0` with the sum of the local traces on
`X(k_n)`. It follows that for `F` and `G` these alternating traces are images of the same element
`∑_{x ∈ X(k_n)} t(n,x)` under `ι` and `κ`. The Lean proof uses cohomological finiteness to
restrict each alternating sum to a finite interval of integers.

The general linear algebra steps apply to that finite interval.

- `exists_unit_power_relation`. If `x` is a unit of a finite-dimensional algebra over `E`, choose
  a monic polynomial `p` annihilating `x⁻¹`. For `d = deg p`, multiply `p(x⁻¹) = 0` by `x^(n+d)`
  to express `x^n` as an `E`-linear combination of `x^(n+d-j)` for `j < d`.
- `exists_power_evaluation_relation`. For an `E`-linear functional, evaluations of those powers
  satisfy the same relation. If every evaluation lies in the image of an embedding `A → E`,
  apply an `A`-linear retraction `E → A` to the relation. Linearity gives a relation over `A`
  between the values at `n` and strictly later indices.
- `power_evaluation_zero_eq`. Consider two such sequences `s, t : ℕ → A` that agree at positive
  indices. Expand `s(0)` by its relation, substitute `t` at those positive indices and expand
  each `t` term by its own relation. Interchange the sums and substitute `s` at the positive
  indices. The relation for `s` collapses the inner sum. Substituting `t` at positive indices
  again gives the expression for `t(0)`.
- `finrank_sum_eq_of_trace_pow_embeddings`. Use the algebra of tuples of endomorphisms of the
  cohomology groups, the unit given by the tuple of Frobenius automorphisms, and the alternating
  sum of the traces as the linear functional. At power zero this functional is the alternating
  dimension sum, an integer. The two sequences of values in `A` have this integer as their
  respective value at zero and the common lifted sum of local traces at positive indices.
  Equality at zero gives equality of the integers because `A` has characteristic zero.

## Origin

The cohomological input is the Grothendieck–Lefschetz trace formula. Deligne, *Rapport sur la
formule des traces*, SGA 4½, §3, Théorème 3.2, p. 86, relates the sum of the local Frobenius traces
to the alternating cohomology trace for positive Frobenius powers. The comparison above is a
consequence for bounded constructible complexes in the Weil model, using the trace formula in
`WeilConjectures.ZetaFunction.TraceFormula` and the linear relations for powers of invertible
operators. For the character lines of a cyclic cover, one can take `A` to be a cyclotomic
field, with the two embeddings related by the corresponding cyclotomic automorphism.
