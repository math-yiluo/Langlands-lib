# Reduction of Jacquet nonvanishing for split types of level `(x, 0)`

Module `Langlands.BushnellKutzko.SplitTypeJacquet.Reduction`.

- `ZeroSecondLevelSplitTypeJacquetReductionStatement` is the proposition that
  `MaximalOrderBetaExtensionStatement`, `BetaExtensionDeterminantComparisonStatement`,
  `NestedBetaExtensionInductionStatement` and `NestedBetaExtensionTransferStatement`
  together imply `ZeroSecondLevelSplitTypeJacquetStatement`. The universes of the field, of
  the representation `π` and of the type in the conclusion are independent; the four
  premises are taken at the field universe and at universe zero for the spaces of the
  representations, as written in the Lean statement.
- `zeroSecondLevelSplitTypeJacquet_of` proves this proposition.

Proof. `SimpleCharacterTransferStatement` holds by `simpleCharacterTransferReduction`
applied to `pureStratumSimpleApproximation`, `simpleStratumGroupProperties`,
`simpleCharacterRestrictionTheorem` and `simpleCharacterChoice`.
`HeisenbergRepresentationStatement` holds by `heisenbergRepresentation_of` applied to
`simpleCharacterPairing`, `simpleCharacterIntertwining` and `simpleStratumGroupProperties`.
A type satisfying `IsGLZeroSecondLevelSplitType` is of level `(0, 0)` or of level `(x, 0)`
for some `x`, in the sense of `IsPositiveZeroSplitType`. In the first case
`levelZeroSplitType_jacquet` of the module `LevelZeroCase` applies, in the second
`positiveZeroSplitType_jacquet` of the module `PositiveCase`. Both conclude
`HasProperJacquetModule`, which is by definition the conclusion of
`ZeroSecondLevelSplitTypeJacquetStatement`. Neither case uses the irreducibility of `π`.

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993). `ZeroSecondLevelSplitTypeJacquetStatement` is the nonvanishing assertion of Theorem
(8.3.3), printed p. 291 (PDF p. 303), for split types of level `(x, 0)`, `x ≥ 0`,
Definitions (8.1.2) and (8.1.4), printed p. 267 (PDF p. 279); the book treats the two
levels together by setting `E = F` and `κ` trivial when `x = 0`, printed p. 290 (PDF
p. 302). The four premises are (5.2.2)(i) for a maximal order `𝔅` and (5.2.2)(ii), printed
p. 166 (PDF p. 178), (5.2.5), printed p. 169 (PDF p. 181), and (5.2.7), printed p. 170 (PDF
p. 182). The proposition `ZeroSecondLevelSplitTypeJacquetReductionStatement` is not a
statement of the book: it records which results on `β`-extensions the Library's proof of
(8.3.3) uses. The transfer of simple characters is (3.6.1), printed p. 127 (PDF p. 139),
and the Heisenberg representation is (5.1.1), printed p. 158 (PDF p. 170).
