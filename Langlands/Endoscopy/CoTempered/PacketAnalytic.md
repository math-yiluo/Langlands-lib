# The mixed family for the marked packet induction

`PacketSeries.PacketCompact.AnalyticData` separates the analytic inputs
for a fixed compact diagram in Steps 1–3 of AGIKMS, Theorem 6.5.1
(pp. 114–116). The six arrows have matrix factors and Weyl realizations
off the exceptional sets on the imaginary locus. The maximal map has
cleared compact coefficients and is holomorphic at zero in the compact
charts. The geometric data specify the reflection, its representative,
the shared radical measure, the self-dual measure and both multipliers.
Near one chamber point the individual normalized operators must satisfy
the weak flat-section tests wherever both multipliers are nonzero.

`AnalyticData.mixedFamily` constructs `MixedFamily` for the diagram of
the two tensor images assuming injectivity of the maximal operator at
zero. `MatrixFactors.presentation` and `MatrixFactors.products` supply
the denominators and four products for the very same upper series. The
lift in the maximal packet series has the prescribed representative by
construction. An open neighborhood of the chamber point supplies the
nonempty open set. At each admissible parameter `realizes_iff_flat`
converts the flat tests to the two Weyl integral formulas. The lemma
leaves injectivity separate so it can be deduced from the action on the
actual packet induction when applying the marked comparison.
