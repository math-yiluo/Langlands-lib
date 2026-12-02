# Certified pole comparisons over totally complex base fields

The module `Langlands.Global.Factors.RelativeCertifiedPoleComparisonsTCProof` proves
`Langlands.Global.PoleComparison.RelativeCertifiedPoleComparisonsTCStatement.{uF, uW, uP}`
as `Langlands.Global.PoleComparison.relativeCertifiedPoleComparisonsTC`, at all three
universe levels. The statement is the totally complex form of the Library's
`RelativeCertifiedPoleComparisonsStatement`, the witnessed relative form of Henniart (2000),
Corollaire 2.4 and Lemme 2.8 ([target statement](PoleComparisonTCStatement.md), §1).

## The statement

For number fields `F` and `E` in `Type uF` with `E/F` Galois and `F` totally complex, with
compact adele quotient of `F`, an arithmetic fundamental class family `c`, a finite place
`v` of `F` and a nontrivial additive character `ψ` of `F_v`, the witnessed relative pairs
at `v` admit certified pole comparisons:
`RelativeCertifiedPoleComparisons.{uF, uW, uP} F E c v ψ`.

## Proof

`RelativeCertifiedPoleComparisonsTCStatement` is `RelativeCertifiedPoleComparisonsStatement`
with one more instance argument, `[NumberField.IsTotallyComplex F]`, placed after
`[NumberField F]`. The universe levels are the same and the rest of the body is identical
([target statement](PoleComparisonTCStatement.md), §3). The proof introduces the fields with
their eight instance arguments, the family `c` with `hc : IsArithmeticClassFamily c`, the
place `v` and the character `ψ`. It then applies the Library theorem
`relativeCertifiedPoleComparisons : RelativeCertifiedPoleComparisonsStatement.{uF, uW, uP}`
([its proof](RelativeCertifiedPoleComparisonsProof.md)) to `F E c hc v ψ`. That theorem holds
for every Galois extension of number fields, so the proof never uses the instance that the
base field is totally complex.

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur un corps
p-adique*, Invent. Math. 139 (2000), 439–455 (`henniart-2000-simple-proof`): Théorème 2.4 and
its Corollaire, printed p. 445, and Lemme 2.8 with its proof, printed pp. 447–448. The
differences between the Library's relative, witnessed statement and the source are listed in
`RelativeCertifiedPoleComparisonsStatement.md`.
