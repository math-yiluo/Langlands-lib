# Central projection on a locus preserved by the compact centre

`exists_centrallyCovariant_with_stableOrbitalValuesAt_and_traces` starts with a
test satisfying the stable orbital formula at the points of a locus preserved
by the compact norm-one centre and the Euler–Poincaré trace formula for
representations with inverse central character. It produces a test with full
central covariance that satisfies both formulas.

For a nonzero complex coefficient space,
`continuous_coefficientCharacter_of_nontrivial` obtains continuity of the central
character by evaluating the coefficient action at a nonzero vector and applying
a linear functional taking value one on that vector. The orbit map is continuous
in the module topology by algebraicity of the action and finite-dimensionality
of the acting algebra. The proof uses the weighted average with Haar probability
measure on the compact norm-one centre. It applies
`hasStableOrbitalValuesAt_centralAverageTestFunction` using the input formula at
each central translate of the point. The covariance and trace comparison use
`isCentrallyCovariant_centralAverageTestFunction` and
`hasTrace_centralAverageTestFunction_iff`.
[Central averaging and the stable orbital formula](RightFrame/HarrisTaylorCMKottwitzCentreStableAverage.md)

If the complex coefficient space is zero, `TestFunction.zero` has full central
covariance for every character. All its orbital integrals are zero, and the
coefficient operator has zero trace. The relative cohomology groups are
subsingletons because their cocycles take values in the zero tensor product, so
the Euler–Poincaré characteristic vanishes. The zero integrated operator therefore
has the required trace for every denominator.

## Source

The construction is the weighted compact-centre projection of the two test
identities in Kottwitz's argument. The same proof applies to a locus preserved
by the averaging translations.

R. E. Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), 653–665, registered as
`kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
Section 3 gives covariance under the positive split centre on printed p. 658,
and the stable orbital and packet-average trace formulas in Lemmas 3.1–3.2
on p. 659. Equation (4.1) and Lemma 4.1 on p. 660 give the trace formula
and its regrouping by stable classes. [Original article](https://doi.org/10.1007/BF02100620)
