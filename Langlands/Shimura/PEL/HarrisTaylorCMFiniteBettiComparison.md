# The λ-adic comparison from finite Betti cochain models

`Langlands.Shimura.PEL.HarrisTaylorCMFiniteBettiComparison` reduces the
comparison of `λ`-adic and Betti cohomology of a Harris level to finite cochain
models on the space `X_U(ℂ)` of complex points of the level. Throughout:
- `R = HarrisCoefficientIntegers K p` and `ℓ = harrisCoefficientPrime p`;
- `X_U(ℂ) ≅ I × Sh_U(ℂ)` is given by a complex uniformization `u`.

## Main declarations

- `CMHarrisFiniteBettiCochains`: the finite cochain data.
  - `integral`: a cochain complex of `R`-modules with finitely generated terms
    (`finite_integral`).
  - `rational`: a cochain complex of `K`-modules.
  - `reductions i`: an isomorphism of `ℕᵒᵖ`-diagrams between the `i`-th
    cohomology of the reductions modulo `ℓ^r` of `integral` (`reductionTower ℓ`)
    and the `i`-th ordinary cohomology of the analytic torsion coefficient
    sheaves `cmHarrisComplexTopologicalCoefficientSystem` on `X_U(ℂ)`.
  - `betti i`: an isomorphism of the `i`-th cohomology of `rational` with
    `I → H^i(Sh_U(ℂ), 𝒲)` (`cmHarrisBettiCohomology`).
  - `scalars l`: for each place `λ` of `K` above `p`, an isomorphism between
    `integral` extended to `K_λ` along `harrisCoefficientComponentMap K p l` and
    `rational` extended along `K → K_λ`.
- `cmHarrisEllAdicFiniteBettiIso artin P i`: given the Library statement
  `ArtinCohomologyComparisonStatement` as the hypothesis `artin`, the module
  underlying the `ℓ`-adic cohomology `cmHarrisEllAdicCohomology` in degree `i`
  is isomorphic to the `i`-th cohomology of `P.integral`.
- `cmHarrisLambdaBettiOfFiniteCochains artin P l i`: the `K_λ`-linear equivalence
  between the `λ`-adic cohomology `cmHarrisLambdaCohomology` in degree `i` and
  `K_λ ⊗_K (I → H^i(Sh_U(ℂ), 𝒲))`.

The derived-category instance on étale sheaves of the level is taken on
`(cmGeometricSchemeTower …).obj U`, the form used by `cmHarrisLambdaCohomology`.

## Proof

Proper base change and the Artin comparison
(`cmHarrisGeometricToTopologicalTorsionCohomologyIso`) identify the diagram of
étale torsion cohomology modules with the ordinary cohomology of the analytic
torsion sheaves. The `ℓ`-adic module is the limit of that diagram
(`cmHarrisEllAdicVIso`), and `reductions` identifies the diagram with the
cohomology of the reductions of `integral`. Because the terms of `integral` are
finitely generated, the limit of the cohomology of the reductions is the
cohomology of `integral` (`harrisCoefficientCochainReductionLimitIso`).

Both coefficient maps to `K_λ` are flat, so extension of scalars commutes with
cohomology of complexes (`mapHomologicalComplexHomologyIso`). Then `scalars`
identifies the scalar-extended cohomology of `integral` with that of
`rational`, and `betti` computes the latter. Scalar extension of modules is
converted to tensor products by
`Langlands.Scheme.Modules.extendScalarsAlgebraEquiv`.

The inverse-system convention is that of Milne, *Étale Cohomology*, Chapter V,
§1, pp. 163–164. The coefficient systems are those of Harris–Taylor, §III.2,
pp. 94–95, and Kottwitz (1992), p. 655.
