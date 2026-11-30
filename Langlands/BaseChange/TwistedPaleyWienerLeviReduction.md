# Twisted trace Paley–Wiener from Jacquet descent and the discrete case

The module `Langlands.BaseChange.TwistedPaleyWienerLeviReduction` (namespace
`Langlands.BaseChange.TwistedLeviPaleyWiener`) defines

```lean
def TwistedPaleyWienerLeviReductionStatement : Prop :=
  TwistedLeviJacquetDescentStatement.{u, v, z} →
    TwistedLeviDiscretePaleyWienerStatement.{u, v, z} →
      TwistedTracePaleyWienerStatement.{u, v, z}
```

and proves it at arbitrary independent universes (`twistedPaleyWienerLeviReduction`).
The two premises are the Jacquet descent identity and the discrete case of the twisted
trace Paley–Wiener theorem on the Levi products of `GL_n(E)`, as stated in
`Langlands.BaseChange.TwistedLeviPaleyWienerStatements`. The conclusion is the twisted
trace Paley–Wiener theorem of `Langlands.BaseChange.TwistedPaleyWienerStatement`. The
module does not prove either premise.

## Proof

`twistedTracePaleyWiener_of_inputs` (module `Langlands.BaseChange.TwistedPaleyWienerReduction`)
derives the target from six propositions on Levi products. The theorem
`twistedTracePaleyWiener_of_jacquetDescent_discrete` supplies four of them with the
following theorems:

- `twistedLeviInductionTransfer` (`TwistedLeviInductionTransferStatement`, module
  `Langlands.BaseChange.TwistedLeviInductionTransferProof`);
- `twistedLeviGoodRestriction` (`TwistedLeviGoodRestrictionStatement`, module
  `Langlands.BaseChange.TwistedLeviGoodRestrictionProof`);
- `twistedLeviInducedSpan` (`TwistedLeviInducedSpanStatement`, module
  `Langlands.BaseChange.TwistedLeviInducedSpanProof`);
- `twistedLeviTraceGood` (`TwistedLeviTraceGoodStatement`, module
  `Langlands.BaseChange.TwistedLeviTraceGoodProof`).

The descent and discrete premises are passed through unchanged, so the field,
extension and carrier universes are the same on both sides.

## Pseudo-coefficients

`twistedPseudoCoefficientExistence_of_jacquetDescent_discrete` derives
`TwistedPseudoCoefficientExistenceStatement.{u, v, z}` from the same two premises. It
applies `twistedPseudoCoefficientExistence_of_spectrumSplitting` (module
`Langlands.BaseChange.TwistedPseudoCoefficientSeparationReduction`) to the trace
Paley–Wiener theorem above and to `twistedPseudoCoefficientSpectrumSplitting` (module
`Langlands.BaseChange.TwistedPseudoCoefficientSpectrumSplitting`). It uses the supplied
Haar measure and twisting isomorphism of the pseudo-coefficient statement.

## Sources

This is the induction on Levi products in the proof of Rogawski, *Trace Paley–Wiener
theorem in the twisted case*, Trans. Amer. Math. Soc. 309 (1988), Proposition 11.2
(printed pp. 228–229). The descent identity comes from Lemma 8.2 (printed p. 222) and the
discrete case from Propositions 9.1 and 10.1 (printed pp. 223–228). The application to
pseudo-coefficients is Henniart–Lemaire (2011), II.5.13 (printed pp. 113–114).
