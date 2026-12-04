# Level comparisons for the CM λ-adic cohomology tower

The theorem `cmHarrisLambdaLevelComparisons` in
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame` proves
`CMHarrisLambdaLevelComparisonsStatement.{wS, wR}`.
[HarrisMiddleDegreeGaloisStatement](HarrisMiddleDegreeGaloisStatement.md)

For a coefficient system `ρ` over a number field `K` and a small level `U`, assume
that `A` is a division algebra. For every admissible representation `π_f` of the
finite adelic points over `K`, every rational prime `ℓ` with derived-category
instances for the level sheaves and coefficient modules, every place `λ` of `K`
above `ℓ` and every degree `i`, the conclusion gives
`CMHarrisLambdaTowerFixedVectorComparison`, continuity of Galois orbits on the
level cohomology (`CMHarrisLambdaCohomologyContinuous`), and finite dimensionality
over the completion `K_λ` of the Hecke multiplicity space. This space is the
linear Hom over the level Hecke algebra `H(U)` with coefficients in `K_λ`.
Its source is the `U`-fixed vectors of `π_f` extended to `K_λ` and its target
is the `U`-fixed vectors of `cmHarrisLambdaTowerExtendScalars … K_λ`. Here the
subgroup for fixed vectors is `(inverseOpposite U.obj).subgroup`.

## Proof

Apply `cmHarrisLambdaLevelComparisonsReduction` for the same datum, coefficient
system and small level. For each `ℓ`, the two derived-category instances, `λ`
and `i`, the antecedent `CMHarrisLambdaTowerAdmissibleContinuousStatement` is
proved by `cmHarrisLambdaTowerAdmissibleContinuous` at the same universes `wS`
and `wR`. The reduction uses the resulting fixed-vector comparison to transport
continuity to the level. Admissibility of the tower and of `π_f` gives finite
dimensionality of the fixed spaces, which the reduction carries through scalar
extension to obtain finite dimensionality of the Hecke multiplicity space.
[HarrisLevelComparisonsReductionProof](HarrisLevelComparisonsReductionProof.md),
[HarrisTaylorCMLambdaAdmissibleProof](../HarrisTaylorCMLambdaAdmissibleProof.md)

Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura
Varieties* (2001), III.2, printed pp. 96–97, identify the level cohomology with
invariants in the tower and give the admissible finite-adelic action and
continuous Galois action. The Hecke multiplicity space is the linear Hom
construction of Kottwitz, *On the λ-adic representations associated to some
simple Shimura varieties* (1992), printed p. 655.
