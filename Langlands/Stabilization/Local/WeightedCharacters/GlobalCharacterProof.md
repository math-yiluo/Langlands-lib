# Convergence of the ordinary global weighted character

`globalCharacter` proves `GlobalCharacterStatement`, the convergence and
linearity assertion for Mœglin–Waldspurger X.4.9 (1), pp. 1200–1201.

Apply `unramifiedGrowth`, the proof of `UnramifiedGrowthStatement` in the
module `UnramifiedGrowthProof`, with additive Haar measure on the full
imaginary space. The absolute norm of each prime outside the selected set
exceeds one (`NumberField.HeightOneSpectrum.one_lt_absNorm`). The scalar
hypotheses thus give both invariance under the real split space of each
Levi and a weighted integral bound on the full space.

For each Levi, `project_weight` applies that invariance to the difference
between the parameter and its orthogonal projection on the split space.
Adding back the projected component identifies the full evaluation with
the evaluation on the orthogonal complement. The projection onto that
complement is surjective, since it fixes every vector there. Consequently
`quotient_bound` can use `WeightedL1.of_surjective` with the same exponent
for any choice of Haar measure on this quotient.

Pairing with the rapid decay hypothesis via `converges_of_rapidDecay`
gives absolute integrability at every Levi. Each row `InducedRow.invariant`
is a linear map: the compact invariantization `compactTheta` composed with
the identification of the test spaces. Additivity passes through the global
sum by `value_add`, which uses the convergence just proved for both
summands, and homogeneity by `value_smul`, which needs no convergence.
