# Regular-coefficient cohomology vanishing for `SU(p, n - p)`

`Langlands.Archimedean.specialUnitaryRegularVanishing` proves
`Langlands.Archimedean.SpecialUnitaryRegularVanishingStatement`. For `p ≤ n`,
write `𝔤 = 𝔰𝔩_n(ℂ)` and `K = S(U(p) × U(n - p))`, with complexified Lie
algebra `𝔨`. Let `V` be an irreducible admissible unitarizable `(𝔤, K)`-module
and let `F` be an irreducible finite-dimensional `𝔤`-representation of regular
highest weight. Then `H^i(𝔤, 𝔨; V ⊗ F)` is zero for `i ≠ p (n - p)`.
The statement page derives the vanishing from Vogan and Zuckerman's
Theorems 5.5 and 5.6.
[Statement and source](SpecialUnitaryRegularCohomologyStatement.md)

## Proof

The Lean theorem applies `specialUnitaryRegularVanishing_of_unitaryTrick_of_harmonic`
to `specialLinearUnitaryTrick` and `specialUnitaryRegularHarmonic`. Weyl's
unitary trick supplies a positive Hermitian form on `F` for which `𝔰𝔲(n)`
acts by skew-Hermitian operators. The harmonic theorem gives vanishing outside
degree `p (n - p)` for `F`-valued forms that vanish whenever an argument lies
in `𝔨` and are killed by both Koszul differentials and both contractions.
[Unitary trick](SpecialLinearUnitaryTrickProof.md) ·
[Harmonic theorem](SpecialUnitaryRegularHarmonicProof.md)

Schur's lemma gives the Casimir scalar `c` on `F`. On `V`, the Casimir
operator minus `c` times the identity is a `(𝔤, K)`-endomorphism, so
irreducibility makes it zero or bijective. In the bijective case, Wigner's
lemma gives vanishing in all degrees. In the equal-scalar case the summed
Laplacian on relative cochains is zero. Positivity forces the individual
wedge and contraction operators to kill each cochain. Applying all linear
functionals on `V` to the first tensor factor gives `F`-valued forms
satisfying the harmonic theorem. These forms are zero outside degree
`p (n - p)`, so the relative cochains and hence the cohomology in those
degrees are zero.
[Casimir reduction](SpecialUnitaryRegularCochainStatement.md) ·
[Laplacian computation](SpecialUnitaryRegularLaplacian.md)
