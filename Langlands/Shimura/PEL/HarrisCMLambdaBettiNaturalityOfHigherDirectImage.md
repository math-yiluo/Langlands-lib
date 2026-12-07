# The natural λ-adic and Betti comparison from Artin's higher direct image vanishing

`Langlands.Shimura.PEL.HarrisCMLambdaBettiNaturalityOfHigherDirectImage` proves
`CMHarrisLambdaBettiNaturalityStatement` (module
`Langlands.Shimura.PEL.HarrisCMLambdaBettiNaturalityStatement`) for every coefficient
representation `ρ`, from one hypothesis:
`Langlands.Cohomology.ArtinComparison.ArtinComparisonHigherDirectImageStatement`.
That statement says that for every smooth quasi-compact complex scheme `X`, every
commutative ring `R` and every finite locally constant étale `R`-module sheaf `F`, the
higher classical direct images `R^{q+1} ε_* ε^* F` vanish, where `ε^*` sends an étale
sheaf to its analytification on `X(ℂ)`. This is the positive-degree input of the
Leray proof of Artin's comparison theorem: SGA 4, Tome 3, Exposé XI, Théorème 4.4(ii),
printed p. 74, with the Leray deduction of 4.4(iii) on printed p. 75 (PDF pp. 77–78,
`sga4-1973-tome3-deligne-xvii-original-scan`). This file does not prove that statement: it is a hypothesis of the
definition and of the first theorem below, and the second theorem replaces it by the
étale-local effacement statement, which implies it.

## Main declarations

- `cmHarrisLambdaBettiNaturalIsoOfHigherDirectImage hacyclic u ℓ lam i`: for a complex
  uniformization `u`, a finite place `ℓ` of `ℚ`, a place `λ` of `K` above `ℓ` and a
  degree `i`, the isomorphism of presheaves on all small-level transporters
  `H^i_λ ⋙ forget ≅ H^i_Betti(I × Sh) ⋙ (K_λ ⊗_K –)` between the λ-adic level
  cohomology with its Galois action forgotten and `K_λ ⊗_K` the Betti cohomology of the
  product of copies of the complex quotient indexed by the uniformization. Its type is
  the one inside `Nonempty` in `CMHarrisLambdaBettiNaturalityStatement`.
- `cmHarrisLambdaBettiNaturality_of_higherDirectImage hacyclic`: the statement
  `CMHarrisLambdaBettiNaturalityStatement` itself, witnessed by that isomorphism.
- `cmHarrisLambdaBettiNaturality_of_effacement heff`: the same conclusion from
  `ArtinEtaleLocalEffacementStatement`, Artin's étale-local effacement of positive
  classical cohomology, through
  `Langlands.Cohomology.ArtinComparison.artinComparisonHigherDirectImage_of_effacement`.

## Proof

Fix `u`, `ℓ`, `λ` and `i`. The definition
`cmHarrisLambdaBettiNaturalIsoOfHigherDirectImage` is
`cmHarrisLambdaBettiComparisonIso_of_coefficientScalarTransport` (module
`Langlands.Shimura.PEL.HarrisTaylorCMCompletedScaledBettiComparison`), applied at the
prime `ℓ`, the place `λ` and the uniformization `u`. Its inputs are supplied as follows.

- The Artin unit `F → ε_* ε^* F` is invertible on finite locally constant sheaves on each
  complex level of the tower: this is the Library theorem
  `Langlands.Cohomology.ArtinComparison.artinComparisonUnit`, applied to the complex
  levels, which are smooth and proper over `ℂ`
  (`cmHarrisComplexLevel_smooth`, `cmHarrisComplexLevel_isProper`).
- The higher direct image vanishing on each complex level is the hypothesis.
- The integral coefficient scalar transport square
  `CMHarrisIntegralCoefficientScalarTransportStatement` follows from the finite-stage
  section transport by
  `cmHarrisIntegralCoefficientScalarTransport_of_stageSections`
  (module `Langlands.Shimura.PEL.HarrisTaylorCMIntegralTransportFromStages`), and the
  finite-stage section transport `CMHarrisStageSectionTransportStatement` is the
  theorem `cmHarrisStageSectionTransport`
  (module `Langlands.Shimura.PEL.HarrisTaylorCMStageSectionTransport`).
- The derived categories of étale module sheaves on the complex levels, which enter only
  through the comparison's construction, are the standard ones
  (`HasDerivedCategory.standard`). The derived-category universes of the geometric levels
  and of `ℤ_ℓ`-modules are those fixed in the statement.

The resulting natural isomorphism is the one required by
`CMHarrisLambdaBettiNaturalityStatement`; the division hypothesis of that statement is not
used.
