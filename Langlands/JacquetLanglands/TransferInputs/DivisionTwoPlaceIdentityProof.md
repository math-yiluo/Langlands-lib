# Proof of the two-place character identity

`Langlands.JacquetLanglands.divisionTwoPlaceIdentity` proves
`DivisionTwoPlaceIdentityStatement.{u, uV, uW}` with all three universe parameters free.
The [statement](DivisionTwoPlaceIdentity.md) gives the product character identity at
corresponding regular pairs, including the prescribed division-side constituent paired
with the trivial representation at the second place.

The proof applies [`divisionTwoPlaceIdentityReduction`](DivisionTwoPlaceIdentityReduction.md)
to the following five inputs.

1. `TraceFormula.divisionAlgebraCuspidalProductTraceComparison` compares the two
   cuspidal traces on matching product tests.
2. `TraceFormula.generalLinearCuspidalTestSpectralExpansion` gives the split
   cuspidal spectral expansion and strong multiplicity one.
3. `TraceFormula.groupSchemeL2ExactRestrictedTraceFactorization` factors the traces
   of restricted tensor product summands.
4. `Automorphic.DivisionHeckeClass.divisionOutsideComponentsPlaceLevel` gives a
   uniform level at each place of the finite exceptional set for the division
   summands with prescribed outside components. The theorem
   `divisionAlgebraRelativeHeckeClassPlaceLevelReduction` combines these levels into
   a common adelic level and uses fixed-level finiteness on the compact quotient
   and archimedean isotypy to obtain relative Hecke-class finiteness.
5. `Automorphic.generalLinearCanonicalCuspidalLocalGenericity` gives genericity
   of the local components on the split side.

The reduction implements the passage from the global traces to local character
values. Its comparison and isolation argument is based on Deligne–Kazhdan–Vignéras,
*Représentations des algèbres centrales simples p-adiques*, §B.1.a–e (printed
pp. 78–81), with the product character equation at the opening of §B.1.f
(printed p. 81).
