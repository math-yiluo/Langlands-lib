# Proof of admissibility from a central character

`Langlands.RealReductive.centralCharacterAdmissibility` proves
`CentralCharacterAdmissibilityStatement`: for a linear real reductive group, a `(𝔤_ℂ, K)`-module
`X` that is finitely generated over `U(𝔤_ℂ)` and has an infinitesimal character `χ` is
admissible. This is Harish-Chandra's admissibility theorem in the form of Wallach, *Real
Reductive Groups I* (1988), Corollary 3.4.7, printed p. 84, deduced there from Theorem 3.4.1,
printed pp. 82–84. The Lean proof below goes through the associated graded module and a
finiteness criterion for modules over a symmetric algebra. No condition of inner type is used.

## Route

1. **A `K`-stable generating subspace** (`GKModule.exists_subrepresentation_generates`). The
   `K`-orbits of finitely many generators span a finite-dimensional `K`-stable subspace `W`
   that generates `X` over `U(𝔤_ℂ)`.
2. **The associated graded.** The filtration `U_n(𝔤_ℂ) W` has the associated graded
   `gr X = ⊕ₙ U_n W / U_{n-1} W` (`GKModule.gradedSpace`). `S(𝔤_ℂ)` acts on it
   (`GKModule.gradedSymmetricAction`, through `moduleSymmetricAction` of
   `EnvelopingModuleSymbolAction`), and `K` acts on it (`GKModule.gradedAction`). These actions are:
   - finite: `gr X` is generated over `S(𝔤_ℂ)` by the image of `W`
     (`GKModule.finite_gradedSymmetricAction`);
   - compatible: `Ad(k)` on `U(𝔤_ℂ)` restricts to `R.pairAdjoint k` on `𝔤_ℂ`
     (`GKModule.envelopingAdjoint_ι_eq_pairAdjoint`, `GKModule.gradedAction_symmetric`);
   - of continuous finite orbits (`GKModule.hasContinuousFiniteOrbits_gradedAction`).

   Since `K` acts semisimply, `gr X` and `X` have the same `K`-types with the same multiplicities
   (`GKModule.gradedEquiv`). So admissibility of `gr X` gives admissibility of `X`
   (`GKModule.isAdmissible_of_gradedAction`).
3. **Symbols acting by zero.**
   - `𝔨` preserves `W`, because `1 ⊗ Y` for `Y ∈ 𝔨₀` acts as the derivative of `exp(tY)`
     (`GKModule.lieAction_mem_of_mem_kAlgebra`). By `moduleSymmetricAction_ι_eq_zero_of_stable`
     (module `EnvelopingModuleSymbolVanishing`), the ideal `(𝔨)` acts by zero on `gr X`
     (`GKModule.kAlgebraIdeal_le_ker_moduleSymmetricAction`).
   - Fix an adapted orthonormal basis (`InfinitesimalBound.IsAdapted.exists`). The trace powers
     `tr(Ω^m)` are central (`tracePowerElement_mem_envelopingCenter`, module
     `TracePowerCentralElements`), so they act on `X` by the scalars `χ(tr(Ω^m))`. By
     `moduleSymmetricAction_trace_pow_eq_zero`, their symbols `tr(Ω̂^m)`, `m ≥ 1`, act by zero on
     `gr X` (`GKModule.moduleSymmetricAction_symbolTracePower_eq_zero`).
4. **Integrality of invariants.** By `RealReductiveGroup.exists_symbolRelation` (module
   `SymbolInvariantIntegrality`), every `K`-invariant `f ∈ S(𝔤_ℂ)` satisfies a monic relation
   `f^n + ∑ c_i(tr(Ω̂^{•+1})) f^i ∈ (𝔨)`. Under the action on `gr X` the coefficients become
   constants `c_i(0)`, and the relation maps to zero. So `f` acts by an operator integral over `ℂ`
   (`isIntegral_of_monicRelation`).
5. **Admissibility.** `isAdmissibleGKModule_of_isIntegral_invariants` (module
   `IntegralInvariantsAdmissibility`) applies to `gr X`, which is therefore admissible. By
   step 2, so is `X`.

`isAdmissible_of_symbolRelation` packages steps 1–3 and 5 with the relation of step 4 as a
hypothesis. `centralCharacterAdmissibility` supplies the relation from
`RealReductiveGroup.exists_symbolRelation`.
