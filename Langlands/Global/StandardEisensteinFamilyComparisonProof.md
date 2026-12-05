# Proof of the regular-patch Eisenstein comparison for finite families of inducing data

Module `Langlands.Global.StandardEisensteinFamilyComparisonProof` proves

```lean
theorem Langlands.Global.standardEisensteinFamilyComparison :
    Langlands.Global.StandardEisensteinFamilyComparisonStatement.{u}
```

at an arbitrary universe `u`, with no hypotheses.
[Statement](AdelicEisensteinStandardFamilyComparisonStatement.md)

The statement is Bernstein–Lapid's comparison of §8.6 in their standard setting, applied to an
inducing datum `∑ v, b v λ · φ v` whose coefficients `b v` are meromorphic in `λ`. Take standard
parabolics `P_I` and `P_Q` of one compatible family. Take a Weyl element `w ∈ W(P_I, P_Q)` with
`w(I) ⊆ Q` and `w⁻¹(Q) ⊆ I`, and a maximal compact `K` in good position. Let `EP` be a
meromorphic function equal to `∑ v, b v λ · E(φ v, λ)` for regular `λ`. Suppose
`∑ v, b v λ · M(w, λ)(φ v) = ∑ i, coeff i λ · ψ i` for regular `λ`. Then for every bound `R`
there is a nonempty open patch, in linear coordinates, on which `wλ` is `R`-regular for `P_Q`
and `EP λ = ∑ i, coeff i λ · E(ψ i, wλ)`.

## Proof

The proof is one application of a Library theorem to five others. It adds no argument of its
own.

`standardEisensteinFamilyComparisonReduction` (module
`Langlands.Global.AdelicEisensteinStandardFamilyComparisonProof`) proves
`StandardEisensteinFamilyComparisonReductionStatement`. That statement is the implication from
the five propositions below to `StandardEisensteinFamilyComparisonStatement`.
[Reduction](AdelicEisensteinStandardFamilyComparisonProof.md)

The theorem applies it to these proofs of the five propositions, all at the same universe `u`:

1. `eisensteinMeromorphicContinuation` proves `EisensteinMeromorphicContinuationStatement`, the
   meromorphic continuation of Eisenstein series (Bernstein–Lapid, Theorem 2.3 (1)).
   [Continuation](AdelicEisensteinContinuationProof.md)
2. `leadingCuspidalInjectivity` proves `LeadingCuspidalInjectivityStatement`: automorphic forms
   with the same leading cuspidal components agree (Theorem 6.3).
   [Injectivity](AdelicLeadingCuspidalInjectivityProof.md)
3. `convergentCuspidalTestExpansion` proves `ConvergentCuspidalTestExpansionStatement`, the
   scalar expansion (6.20) of the cuspidal tests in the region of convergence.
   [Expansion](AdelicConvergentCuspidalTestExpansionProof.md)
4. `cuspidalProjectionDecomposition` proves `CuspidalProjectionDecompositionStatement`: constant
   terms have cuspidal projections, and those projections have exponent decompositions.
   [Projections](AdelicCuspidalProjectionDecompositionProof.md)
5. `leviCuspFormPairingMajorant` proves `LeviCuspFormPairingMajorantStatement`: cusp forms on
   standard Levi subgroups have integrable weighted majorants.
   [Majorants](AdelicLeviCuspFormMajorantProof.md)

How the reduction combines these inputs is described on its own page. It continues each series,
compares the leading cuspidal components of the two sides far in the `w`-chamber, and then
applies the injectivity of Theorem 6.3.

Lean infers the universe levels. The theorem holds at every universe level of the statement.
Its axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
Math. Soc. 37 (2024), registered as `bernstein-lapid-2024-meromorphic-continuation-eisenstein`:
§8.6, p. 225, the comparison `E(M(w', λ)φ, w'λ) = E(φ, λ)` for `w' ∈ W(P, P')`, which the
statement applies to an inducing datum with meromorphic coefficients. The five input theorems
and the reduction have their own pages. Their implemented routes may differ from the source.
