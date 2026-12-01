# The toric inclusion in the augmentation submodule from Weil-pairing orthogonality

The module `Langlands.AbelianScheme.StrictHenselianToricKernelAugmentationReduction` defines
the proposition `StrictHenselianToricKernelAugmentationReductionStatement`,

`StrictHenselianToricWeilOrthogonalityStatement → StrictHenselianToricKernelAugmentationStatement`

(at a universe `u`), and proves it as `strictHenselianToricKernelAugmentationReduction`. It
also proves a lemma of linear algebra, `Langlands.LinearAlgebra.mem_augmentation_of_forall_fixed_eq_zero`.

The premise says that the vectors `x = sp⁻¹ (V_ℓ(t) w)` are orthogonal to the fixed part `V`
for the rational `ℓ`-adic Weil pairing `e_M` along the Mumford polarization `λ_M` of every
ample line bundle `M`: `e_M(x, v) = 0` for `v ∈ V`. The conclusion says that these vectors
lie in the augmentation submodule `I_U = ⨆ g, LinearMap.range (ρ g - 1)`. The propositions
share the Néron-model, specialization and torus data. The orthogonality premise also
quantifies over the pairing's construction proofs, the ample line bundle and the fixed
vector. Their Markdown pages describe them and their source, SGA 7 I, Exposé IX,
Théorème 2.4, the inclusion (2.4.6) and its form 2.5 with a polarization.

## The linear algebra

`Langlands.LinearAlgebra.mem_augmentation_of_forall_fixed_eq_zero`: let `ρ : G →* (M ≃ₗ[K] M)`
be a linear representation of a group on a finite-dimensional vector space over a field
`K`, with fixed vectors `V = actionFixedSubmodule ρ = ⨅ g, ker (ρ g - 1)` and augmentation
submodule `I = actionAugmentationSubmodule ρ = ⨆ g, range (ρ g - 1)` (both from the module
`Langlands.LinearAlgebra.InvariantFormAugmentation`). Let `β : M → M → K` be a bilinear form
with `β (ρ g x) (ρ g y) = β x y`, nondegenerate on the left (`β x = 0` implies `x = 0`) and
on the right. If `β x y = 0` for every `y ∈ V`, then `x ∈ I`.

Proof. Let `Ψ : M → Dual V` send `x` to the restriction of `β x` to `V`.

1. `Ψ` is surjective: `β : M → Dual M` is injective by left nondegeneracy, hence bijective
   since `dim Dual M = dim M` (`LinearMap.injective_iff_surjective_of_finrank_eq_finrank`),
   and restriction `Dual M → Dual V` is surjective
   (`LinearMap.dualMap_surjective_of_injective`). By rank–nullity,
   `dim ker Ψ + dim V = dim M`.
2. `I ≤ ker Ψ`: a vector of `I` pairs to zero with every fixed vector
   (`invariantForm_augmentation_fixed_eq_zero`).
3. `dim I + dim V = dim M` by right nondegeneracy
   (`finrank_augmentation_add_finrank_fixed`, module
   `Langlands.LinearAlgebra.AugmentationSubmoduleRank`).
4. Hence `I = ker Ψ` (`Submodule.eq_of_le_of_finrank_eq`), and the hypothesis says
   `x ∈ ker Ψ`.

## Proof of the reduction

Assume the premise and fix the data of `StrictHenselianToricKernelAugmentationStatement`:
`W`, `L`, `A`, `N`, `ℓ` with `hℓ : IsUnit (ℓ : W)`, the rank of the torus, the monomorphism
`t`, `Ω`, `s`, `hu` and `w`. The construction of the form follows the proof of
`Tate.PrimeAdic.invariantRationalPairing` (module
`Langlands.AbelianScheme.Tate.InvariantRationalPairingProof`).

1. `P` is the proof of `PolarizedFiniteLevel.Prerequisites` assembled from the Library's
   theorems `pullbackTensorComparisonIsIso`, `mumfordBundlePicardZero`,
   `picardZeroUniversalBaseChange`, `picardZeroPullback`, `pullbackTensorComposition`,
   `pullbackTensorUnitCoherence`, `explicitPullbackTensorAssociativity`,
   `tensorMonoidalLeftUnitorComparison`, `pullbackTensorSymmetry`, `dualAbelianBaseChange`
   and `polarizationBaseChange`, and `Wd = PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A`.
2. `GroupScheme.fieldAmpleExistence` gives an ample line bundle `M` on `A`. By
   `fieldBaseChangeAmple` it is ample on every geometric fibre, so its Mumford homomorphism
   `λ_M = PolarizedFiniteLevel.lineBundleMumford P A Wd M` is a polarization
   (`PolarizedFiniteLevel.isPolarization_of_nsmul_mumford` with multiplier `1` and
   `PolarizedFiniteLevel.algebraicallyClosedFieldPolarizationDivision`).
3. `ℓ` is nonzero in `Ω` (image of the unit `hu 1`). The rational Weil pairing
   `e = primeRationalWeilAlongHomBilinearMap … relativeFiniteWeilTransition (Over.mk s) ℓ λ_M`
   is nondegenerate by `primeRationalPolarizationWeilNondegeneracy`.
4. `TateTwist.integralRankOne` gives a trivialization of the integral twist of `Ω`; extending
   scalars gives a `ℚ_ℓ`-linear equivalence `φ` from the rational twist to `ℚ_ℓ`. The form
   `β = e.compr₂ φ` is `ℚ_ℓ`-valued and nondegenerate on both sides, since `φ` is injective.
5. `W` contains a primitive `ℓ^m`-th root of unity for every `m`
   (`CommutativeAlgebra.StrictlyHenselianKummerUnits.exists_isPrimitiveRoot`, as `ℓ^m` is a
   unit of the strictly Henselian ring `W`), and so does `L`. Hence monodromy acts trivially
   on the `ℓ^m`-th roots of unity at `s`
   (`TateTwist.Geometry.levelMonodromy_eq_self_of_isPrimitiveRoot`), and `e`, hence `β`, is
   invariant under the rational monodromy representation `ρ`
   (`primeRationalWeilAlongHomBilinearMap_rationalMonodromyMap`).
6. The rational Tate module `U` is finite dimensional: `A` has a relative dimension `d`
   (`exists_hasRelativeDimension_of_field`) and `Tate.PrimeAdic.geometricPrimeAdicRank`
   applies.
7. For `x = sp⁻¹ (V_ℓ(t) w)` and `v ∈ V`, the premise applied to the same data, to `P`,
   `relativeFiniteWeilTransition`, `M` and `v` gives `e(x, v) = 0`, so `β x v = φ 0 = 0`. The
   lemma `mem_augmentation_of_forall_fixed_eq_zero` for `ρ` and `β` gives `x ∈ I_U`.

## Provenance

The implication is derived. Its mathematical content is the translation, explained in the
Markdown of `StrictHenselianToricKernelAugmentationStatement`, of the orthogonality (2.4.6)
into the augmentation submodule: for a nondegenerate form invariant under the inertia group,
the orthogonal of the fixed part is the augmentation submodule. Here the form is the
polarization form `φ_ξ` of SGA 7 IX 2.5 (2.5.1) for the polarization of an ample line bundle,
made `ℚ_ℓ`-valued, which is invariant because the roots of unity of `ℓ`-power order lie in
`L`.
