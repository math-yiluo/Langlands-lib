# Proof of the nonvanishing consequence of Matsushima's formula on the Harris CM tower

`cmHarrisBettiMatsushima` proves `CMHarrisBettiMatsushimaStatement D C ρ U` (module
`Langlands.Shimura.PEL.HarrisTaylorCMMatsushimaInputs`): if `W` is finite-dimensional over `K`,
`A` is a division algebra and an embedding `K → ℂ` is fixed, a nonzero Betti cohomology group
`cmHarrisBettiCohomology D C ρ U i = H^i(Sh_U(ℂ), 𝒲)` gives an irreducible, admissible,
essentially unitarizable `(𝔤, K_∞)`-module `(π_K, π)` of the archimedean Harris similitude group,
together with the complexified differential `σ` of the coefficient representation on `ℂ ⊗_K W`,
such that `H^i(𝔤, K_∞; π ⊗ (ℂ ⊗_K W)) ≠ 0`.

## Route

The proof does not use the adelic form of Matsushima's formula quoted by Kottwitz (Invent.
Math. 108 (1992), printed p. 655), which is stated for a fixed Hecke multiplicity space and
absolutely irreducible coefficients. It applies Borel–Wallach's formula (Chapter VII, Theorem
VII.5.2, printed p. 148, with the multiplicities of VII.5.1) to one connected component at a
time, for arbitrary algebraic coefficients, on the norm-one unitary group `G¹`. The split
central direction of the similitude group is then restored. The complex points of the tower are
described by Harris–Taylor, §III.1, printed pp. 90–92, and the relative Lie algebra cohomology
is the complex `C^q(𝔤, K; V) = Hom_K(Λ^q(𝔤/𝔨), V)` of Borel–Wallach I.5.1.

## The reduction `cmHarrisBettiMatsushima_of_prerequisites`

The theorem derives the statement from six statements of the Library. Given the hypothesis
`Module.Finite K W` (introduced as a local instance for the prerequisite statements that assume
it), the division hypothesis `hdiv`, the embedding `K → ℂ`, a degree `i` and a nonzero
`cmHarrisBettiCohomology D C ρ U i`, the Lean proof runs as follows.

1. `C.rank_gt_one` gives `1 < n`, hence `0 < n`.
2. **Compact components** (`CMHarrisCompactComponentsStatement D C U`). Applied to `hdiv`, it
   gives `S : CMHarrisCompactComponents`: finitely many components `a`, each with an
   archimedean point `S.archimedean a`, a finite-adelic point `S.finiteAdelic a`, and the lattice
   `Δ = cmHarrisComponentLattice D C U (S.archimedean a) (S.finiteAdelic a)` of the norm-one
   group, discrete (`S.discrete a`) with compact left quotient `Δ \ G¹` (`S.compact a`).
3. **Betti and group cohomology** (`CMHarrisBettiGroupCohomologyStatement D C ρ U`).
   `cmHarrisGroupCohomology_nontrivial_of_betti` turns the nonzero Betti group into a component
   `a` whose group cohomology `H^i(Δ, ℂ ⊗_K W)` is nonzero. The coefficients are the
   restriction to `Δ` of `τ₁ = cmHarrisUnitaryCoefficientRep D C ρ`, the restriction of the
   complexified coefficient representation to `G¹`.
4. **Central weights of the coefficients** (`CMHarrisCoefficientCentralWeightsStatement D C ρ`).
   It gives a complexified differential `ξ` of the real coefficient representation
   `cmHarrisRealCoefficientRep D C ρ` (`IsHarrisDifferential`), whose restriction to the positive
   split scalar decomposes into integral weight spaces (`HasHarrisCentralWeightDecomposition`).
   Its restriction
   `ξ₁ = ξ ∘ harrisUnitaryLieInclusion` to the norm-one Lie algebra is a differential of `τ₁`
   (`IsHarrisUnitaryDifferential`, by `IsHarrisDifferential.unitary`).
5. **Group and smooth relative cohomology** (`HarrisUnitarySmoothGroupCohomologyStatement`).
   For the discrete cocompact `Δ`, it gives the action `π_S` of the norm-one Lie algebra on the
   smooth functions on `Δ \ G¹` by the differential of right translation
   (`IsHarrisUnitarySmoothQuotientDifferential`) and a linear equivalence
   `H^i(Δ, ℂ ⊗_K W) ≃ H^i(𝔤¹, K¹; C^∞(Δ \ G¹) ⊗ (ℂ ⊗_K W))` for the coefficients `(τ₁, ξ₁)`
   (Borel–Wallach VII.2). The relative cohomology is therefore nonzero.
6. **Spectral decomposition** (`HarrisUnitaryMatsushimaSpectrumStatement`).
   `harrisUnitaryMatsushimaSpectrum_nontrivial` turns the nonzero smooth relative cohomology
   into a `(𝔤¹, K¹)`-module `V` that is irreducible, admissible and unitarizable, with
   `H^i(𝔤¹, K¹; V ⊗ (ℂ ⊗_K W)) ≠ 0` (the summand of Borel–Wallach VII.5.1–5.2 with nonzero
   cohomology).
7. **Restoration of the split centre** (`HarrisCentralCohomologyRestorationStatement`).
   It applies to `V`, a `(𝔤¹, K¹)`-module for `harrisUnitaryStabilizerPair` that is
   unitarizable. For every integer `m`, the twisted actions `harrisCentralTwistCompact hp m π_K`
   and `harrisCentralTwistLie m π` form an essentially unitarizable `(𝔤, K_∞)`-module `V_m`
   for `harrisPair`. The positive split central scalar `(r I, r²)` acts on `V_m` by `r^(−m)`.
   Its Lie generator, obtained by differentiating along `r = exp(t)` at `t = 0`, acts by `−m`.
   The inverse character cancels the scalar action `r^m` on the weight-`m` coefficient space.
   For the real coefficient representation `cmHarrisRealCoefficientRep D C ρ` with the
   differential `ξ` and its integral weight decomposition, the nonzero norm-one cohomology
   of step 6 gives an integer `m` with `H^i(𝔤, K_∞; V_m ⊗ (ℂ ⊗_K W)) ≠ 0`.
8. `harrisCentralTwist_irreducible` and `harrisCentralTwist_admissible` carry irreducibility
   and admissibility from `V` to its twist, since the twisted actions restrict to those of `V`.
   The twisted module, the differential `ξ`, and these properties give the conclusion.

## The final instantiation `cmHarrisBettiMatsushima`

Each of the six statements is proved in the Library:

- `cmHarrisCompactComponents D C U` (module `HarrisTaylorCMCompactComponentsProof`);
- `cmHarrisBettiGroupCohomology D C ρ U` (module `HarrisTaylorCMBettiGroupComparisonProof`);
- `harrisUnitarySmoothGroupCohomology` (module `HarrisUnitarySmoothCohomologyComparison`);
- `cmHarrisCoefficientCentralWeights D C ρ` (module `HarrisTaylorCMCentralWeightsProof`);
- `harrisCentralCohomologyRestoration` (module `HarrisTaylorCMCentralRestorationProof`);
- the spectral decomposition, by `harrisUnitaryMatsushimaSpectrum_of_inputs` (module
  `HarrisUnitaryMatsushimaReduction`) from four analytic inputs:
  `harrisUnitarySmoothProjection_preservesSmooth` (orthogonal projections onto closed invariant
  subspaces preserve smooth vectors), `harrisUnitaryHarishChandra` (irreducibility and
  admissibility of the smooth compact-finite constituents), `harrisUnitarySmoothCohomologyFinite`
  (finite-dimensionality of the smooth relative cohomology) and the separation statement, which
  `harrisUnitarySmoothSeparation_of_completeness` derives from the completeness result
  `harrisUnitarySmoothCompleteness`.

All of them are applied to the distinguished real place `C.distinguished` and the index type
`E →+* ℝ` of the real places of `E`. The finite type structure on `E →+* ℝ` is a local
instance, `Fintype.ofFinite`.
