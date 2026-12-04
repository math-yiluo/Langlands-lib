# Proof of the reduction to the singular-cochain comparison

`contractibleConstantSheafAcyclicityReduction` proves
`ContractibleConstantSheafAcyclicityReductionStatement`. Assume the four statements
`ContractibleSingularCochainStatement`, `SingularCochainSheafResolutionStatement`,
`SingularCochainSheafAcyclicStatement` and `SingularCochainGlobalSectionsStatement`. Let `X` be a
contractible, strongly locally contractible paracompact Hausdorff space, `R` a commutative ring,
`M` an `R`-module and `n : ℕ`. Write `A` for the constant sheaf of `M`, `K` for
`sheafComplex R M X` and `Γ` for `Sheaf.CompactSupport.globalSections`, whose right derived
functors are `TopologicalDerivedSections.ordinaryCohomology X R`.

1. By the resolution statement, `augmentation R M X : A[0] ⟶ K` is a quasi-isomorphism. Take
   Mathlib's injective resolution `I` of `A`. The theorem `resolutionLiftStatement` (module
   `Langlands.Cohomology.AcyclicResolution.LiftProof`) gives a cochain map `φ : K ⟶ I` compatible with the augmentations.
2. By the acyclicity statement every term of `K` is `Γ`-acyclic. So the theorem
   `acyclicResolutionComparisonStatement` (module
   `Langlands.Cohomology.AcyclicResolution.ComparisonProof`) shows that the homology map of `Γ(φ)` in degree
   `n + 1`, followed by the inverse of Mathlib's `I.isoRightDerivedObj Γ (n + 1)`, is an
   isomorphism `H^{n+1}(Γ K) ≅ H^{n+1}(X, A)`. It therefore suffices that `H^{n+1}(Γ K)` is
   zero.
3. By the global-sections statement, `globalComparison R M X` is a quasi-isomorphism from the
   singular cochains of the open subspace `⊤` of `X` to `Γ K`. So it suffices that the singular
   cochains of `⊤` have zero cohomology in degree `n + 1`.
4. The subspace `⊤` is homeomorphic to `X` (Mathlib's `Opens.inclusionTopIso`), hence
   contractible. By the contractible statement, `spaceAugmentation` for `⊤` is a
   quasi-isomorphism from `M[0]`, whose homology in degree `n + 1` is zero
   (`HomologicalComplex.isZero_single_obj_homology`).

Each step transports `IsZero` along the inverse of an isomorphism given by a quasi-isomorphism
in degree `n + 1`. The proof uses only the four hypotheses, the two theorems above and Mathlib.
