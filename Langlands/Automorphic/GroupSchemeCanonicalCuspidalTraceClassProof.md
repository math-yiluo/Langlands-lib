# Cuspidal trace class on the canonical quotient

`Langlands.Global.RestrictionSplitCentre.groupSchemeCanonicalCuspidalTraceClass`
proves `GroupSchemeCanonicalCuspidalTraceClassStatement`: for a connected
reductive group \(G\) over a number field \(F\), every quotient test
\(f^1\in C_c(G(\mathbb A_F)^1)\) satisfying `IsPositiveQuotientTestFunction`
acts on the canonical cuspidal Hilbert space
`canonicalFullAEL2CuspidalSubmodule` by a trace-class operator
`canonicalNormOneCuspidalIntegratedAction`.
[Target and normalization](GroupSchemeCanonicalCuspidalTraceClassStatement.md)

## Proof

The proof runs on the positive-torus model of the quotient, built from the
canonical torus `canonicalTorus F G`, its central embedding
`canonicalComponent F G` and the given split presentation `e`. The theorem
`canonicalSubgroup_eq_imageSubgroup` identifies the positive image of this
torus with the canonical subgroup \(A_G\).

1. **Lift.** `groupSchemePositiveQuotientTestLift` gives a smooth compactly
   supported ambient test \(f\) on \(G(\mathbb A_F)\) (`IsAdelicTestFunction`)
   whose positive-factor average
   \(n\mapsto\int_{A^+} f(an)\,da\) is \(f^1\), where \(da\) is
   `normalizedPositiveHaarMeasure`.
   [Test lift](GroupSchemePositiveQuotientTestLiftProof.md)
2. **Trace class on the positive model.** The second conjunct of
   `groupSchemeFullAEL2CuspidalSpectral` makes the ambient integrated operator
   `fullAEL2CuspidalIntegratedAction` of \(f\), for Haar measure on
   \(G(\mathbb A_F)\), trace class on `fullAEL2CuspidalSubmodule`.
   [Positive-torus trace class](GroupSchemeFullAEL2CuspidalSpectralProof.md)
3. **Comparison.** `groupSchemePositiveQuotientCuspidalOperatorComparison`
   equates that operator with `normOneFullAEL2CuspidalIntegratedAction` of the
   positive-factor average. Rewriting the average as \(f^1\) pointwise inside
   the Bochner integral shows that the norm-one operator \(B\) of \(f^1\) on
   the positive model is trace class.
   [Integrated-action comparison](GroupSchemePositiveQuotientCuspidalOperatorComparisonProof.md)
4. **Transport.** The isometric isomorphism `fullAEL2CuspidalEquiv` \(U\)
   from the positive model onto the canonical cuspidal subspace intertwines
   the two right actions (`fullAEL2CuspidalEquiv_rightAction`). A linear
   isometry commutes with Bochner integrals, so the canonical operator \(C\)
   of \(f^1\) equals \(U\circ B\circ U^{-1}\).
   [Cuspidal equivalence](GroupSchemeRestrictionFullAEL2.md)
5. **Ideal law.** `isTraceClass_sandwich` states that a trace-class operator
   composed on both sides with bounded operators is trace class. Applied to
   \(U\circ B\circ U^{-1}\), it gives trace class for \(C\).
   [Trace-class ideal law](../Analysis/TraceClassIdealProof.md)

## Haar normalizations

- **Norm-one group.** The test is integrated against the Library's Haar
  measure `Measure.haar` on `normOneSubgroup F G`, as the target specifies.
  The proof does not rescale it. Its right invariance, which the integrated
  actions and the operator comparison assume, is
  `normOneHaar_isMulRightInvariant_of_connectedReductive`.
- **Ambient group.** The positive-model operator of step 2 uses
  `Measure.haar` on \(G(\mathbb A_F)\).
- **Positive factor.** `normalizedPositiveHaarMeasure` is the positive Haar
  measure divided by `decompositionHaarScalar`. By
  `map_normalizedPositiveHaarMeasure_prod`, its product with the unchanged
  norm-one Haar measure, pushed forward along multiplication
  \(A^+\times G(\mathbb A_F)^1\to G(\mathbb A_F)\), is exactly the ambient
  Haar measure. Because of this normalization, step 1 recovers \(f^1\) and
  step 3 holds with no constant factor.
  [Positive and norm-one Haar](../Global/AdelicSplitCenterHaar.md)
- **Quotient measures.** The canonical measure `canonicalMeasure` on
  \([G]\) and `positiveRationalQuotientHaarMeasure` on the positive-torus
  quotient are both images of `normOneRationalQuotientHaarMeasure` on
  \(G(F)\backslash G(\mathbb A_F)^1\). The identity on representatives is
  measure-preserving between them (`measurePreserving_quotientMeasurableEquiv`).
  Therefore `quotientL2Equiv`, and with it \(U\), is an isometry.
  [Quotient measures](../Global/AdelicRestrictionSplitCentreQuotient.md),
  [quotient L² identification](GroupSchemeRestrictionQuotientL2.md)

## Relation to the source

The source is Getz–Hahn, *An Introduction to Automorphic Representations*
(2024), registered as `getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
Theorem 9.1.2 (Gelfand and Piatetski-Shapiro), printed p. 241 (PDF p. 253),
states that \(R_{\mathrm{cusp}}(f)\) is trace class on
\(L^2_{\mathrm{cusp}}([G])\) for every \(f\in C_c^\infty(A_G\backslash
G(\mathbb A_F))\). The operator \(R(f)\) is defined by (9.2), printed
p. 239 (PDF p. 251), with a Haar measure on \(A_G\backslash G(\mathbb A_F)\);
printed p. 240 (PDF p. 252) describes the test space. The theorem here is the trace-class half of Theorem 9.1.2 over a
number field, for the canonical quotient
\([G]=A_GG(F)\backslash G(\mathbb A_F)\) of (2.21).

By Lemma 2.6.2 and (2.22), printed pp. 68–69 (PDF pp. 85–86), over a number
field \(G(\mathbb A_F)=A_G\,G(\mathbb A_F)^1\) with
\(A_G\cap G(\mathbb A_F)^1=1\). So \(A_G\backslash G(\mathbb A_F)\) is
identified with the norm-one group \(G(\mathbb A_F)^1\) of (2.19). The
statement takes its test on \(G(\mathbb A_F)^1\) with the Library's Haar
measure there, as the source's (9.2) takes a Haar measure on
\(A_G\backslash G(\mathbb A_F)\). The positive-factor normalization above is
the measure form of this product decomposition.

For number fields the source proves Theorem 9.1.2 from Lemma 9.3.3, printed
pp. 247–248 (PDF pp. 259–260), and the evaluation bound (9.13) of §9.4. The
lemma turns a uniform evaluation bound into a Hilbert–Schmidt operator and
gets trace class from Dixmier–Malliavin factorization. The proof of
`groupSchemeFullAEL2CuspidalSpectral` follows the lemma on the positive-torus
model, with integration over the full group \(G(\mathbb A_F)\). It gets the
evaluation bound from rapid decay of cusp forms and the uniform boundedness
principle, not from the estimates of §9.4. The present proof adds the
passage from ambient tests to quotient tests and from the positive model to
the canonical Hilbert space.
