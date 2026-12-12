# Reduction of the λ-adic Lefschetz formula

`FrobeniusCorrespondenceLefschetzReductionStatement` is the implication from
`LambdaAdicComparisonStatement`, `FrobeniusCorrespondencePackageStatement` and
`EtaleFirstLegFrobeniusContractingStatement` to
`FrobeniusCorrespondenceLefschetzStatement`. The implication holds at the four
universe parameters of the λ-adic formula.

The proof `frobeniusCorrespondenceLefschetz_of_comparison` chooses a coefficient
presentation and realizes the lisse system and the correspondence. The
torsor hypothesis supplies the Galois action used both for the trace
in the comparison data and for its mate in the correspondence. The
model Frobenius over the algebraic closure is constructed by the pullback universal property.
Its positive iterate agrees with the specified twist by composition with the
two pullback projections.

The equalizer in schemes over the algebraic closure supplies the fixed locus.
Contraction gives finitely many rational points and makes their maps to the
fixed locus open immersions. Their images are disjoint closed singletons. Any
closed point gives a rational point of the equalizer over the algebraically
closed field, so the finite union contains all closed points and equals the
whole fixed locus by Jacobson density.

The proof uses the proper Lefschetz–Verdier trace formula in
`WeilConjectures.TraceFormula.LefschetzVerdier`. For each local term, the
contraction input identifies the local term of the trace class on a support open
with the original local term. The contracting local term theorem and point normalization in
`WeilConjectures.TraceFormula.ContractingGraph` and
`WeilConjectures.TraceFormula.PointNormalization` then identify it with the
categorical trace of the stalk endomorphism. The correspondence comparison
identifies that trace with the embedded λ-adic local trace and identifies the
global categorical trace with the embedded alternating λ-adic trace. Transport
of the finite sum along `packageFixedPointsEquiv` and injectivity of the
coefficient map give the equality in the fraction field. The realization and
comparison supply finite-dimensionality and eventual vanishing.
