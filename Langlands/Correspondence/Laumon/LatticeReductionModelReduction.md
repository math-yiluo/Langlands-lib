# The lattice-reduction model from the Euler-characteristic comparison

This module proves `LatticeReductionModelReductionStatement` of the module
`Langlands.Correspondence.Laumon.LatticeReductionModelInputs`, whose Markdown page explains the
statement and its role: the comparison of compact-support Euler characteristics
`MonodromyLatticeEulerCharacteristicStatement`, stated through the étale fundamental group,
implies `LatticeReductionModelStatement` (module
`Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicInputs`).

## The statement

`LatticeReductionModelStatement` says: let `k` be a finite field, `ℓ` a prime with
`ringChar k ≠ ℓ`, `X` a smooth integral curve over `k` with function field `K`, `U` a nonempty
open of `X` and `F` a lisse `ℓ`-adic sheaf on `U`. Let `E` be a finite extension of `ℚ_ℓ` inside
`ℚ̄_ℓ` with ring of integers `𝒪_E`, `b` a basis of `n` elements of the generic monodromy
`genericMonodromy X.left U ℓ F` in which `σ ∈ Gal(K^sep/K)` acts by the matrix `A σ ∈ M_n(𝒪_E)`
read in `ℚ̄_ℓ`, and `φ : 𝒪_E →+* Λ` a ring homomorphism to a finite field `Λ`. Then there is a
finite locally constant étale sheaf `G` of `Λ`-modules on `U` with a basis of its generic Galois
module `torsionGenericMonodromy Λ U G` in which `σ` acts by `(A σ).map φ`, and with
`torsionCompactEulerCharacteristic Λ (openOver X U).hom G` equal to
`compactEulerCharacteristic k ℓ (openOver X U) (lisseComplex ℓ U F)`.

`LatticeReductionModelReductionStatement` assumes `MonodromyLatticeEulerCharacteristicStatement`:
on a regular connected separated scheme `Y` of finite type over `k`, if a fundamental group `π`
at a geometric point `t` acts on the stalk `F_t` of a lisse sheaf by matrices `A' g` over `𝒪_E`
and on the stalk `G_t` of a finite locally constant sheaf of `Λ`-modules by `(A' g).map φ`, then
`χ_c(Y_k̄, G) = χ_c(Y_k̄, F)`.

## Main results

**`IntegralMatrices.isOpen_ker_residueMatrixHom`.** Let `ρ` be a representation of a topological
group `G` on a `ℚ̄_ℓ`-vector space `V` with continuous matrix coefficients `g ↦ φ (ρ g v)`, `b` a
basis of `V` and `A : G →* M_n(𝒪_L)`, for a finite extension `L` of `ℚ_ℓ` in `ℚ̄_ℓ`, a
multiplicative family of integral matrices with `A g` the matrix of `ρ g` in `b`. Then the kernel
of the reduction `residueMatrixHom A : G → GL_n(𝒪_L/𝔪_L)` (module
`Langlands.Correspondence.Laumon.IntegralMonodromyMatrices`) is open. Proof: the set of `g` whose
matrix entries are at distance `< 1` from those of the identity is an open neighbourhood of `1`
(continuity of the coefficients `b.coord i (ρ g (b j))`), and on it `A g - 1` has entries in
`𝔪_L` (`mem_maximalIdeal_of_norm_lt_one`); an open subgroup is a subgroup that is a
neighbourhood of `1` (`Subgroup.isOpen_of_mem_nhds`). Unlike
`IntegralMatrices.exists_integral_matrices_isOpen_ker` of that module, the matrices `A` are
given, and compactness of `G` is not used.

**`IntegralMatrices.maximalIdeal_le_ker`.** A ring homomorphism `φ` from `𝒪_L` to a finite field
`Λ` kills the maximal ideal `𝔪_L`. Proof: `ker φ` is a prime ideal; it is nonzero, as it contains
the characteristic of `Λ`, which is nonzero (`Λ` is finite) while `𝒪_L` has characteristic zero;
a nonzero prime of the principal ideal domain `𝒪_L` is maximal (`IsPrime.to_maximal_ideal`),
hence `𝔪_L`, as `𝒪_L` is local.

**`exists_model_of_genericMatrices`.** Let `C` be an integral scheme with function field `K` and
`U` a nonempty open of `C` that is locally noetherian, quasi-compact, regular and connected; let
`t̄ : Spec K̄ ⟶ Spec K ⟶ U` be the geometric generic point, with `K̄` the algebraic closure of
`K^sep`, and `π : Type u` a fundamental group at `t̄` (`PreGaloisCategory.IsFundamentalGroup`).
Given `F`, `E`, `b`, `A`, `Λ`, `φ` as in `LatticeReductionModelStatement`, there are

- a basis `bt` of the stalk `F_t̄` (`ProEtale.LisseMonodromy.StalkSpace t̄ F`) and matrices
  `A' g ∈ M_n(𝒪_E)` such that `A' g` read in `ℚ̄_ℓ` is the matrix in `bt` of the monodromy
  `(universalLisseMonodromy ℓ U K^sep).rep t̄ F (toAut (fiber t̄) π g)` of `g ∈ π`;
- a finite locally constant sheaf `G` of `Λ`-modules on `U`, with a basis of
  `torsionGenericMonodromy Λ U G` in which `σ ∈ Gal(K^sep/K)` acts by `(A σ).map φ`, and a
  basis of its stalk `G_t̄` in which `g ∈ π` acts through `hG.galoisRep t̄ π` by `(A' g).map φ`.

**`latticeReductionModelReduction : LatticeReductionModelReductionStatement`.**

## Proof of `exists_model_of_genericMatrices`

Write `π₁ = Aut (fiber t̄)` and `ρ` for the universal monodromy `π₁ → GL(F_t̄)`.

1. **From the Galois group to `π₁`.** weil-conjectures' `upperStarStalkLinearEquiv` identifies the
   stalk of the pullback of `F` to `Spec K` at `Spec K̄`, the space of the generic monodromy, with
   `F_t̄`; let `bt` be the transport of `b`. By `toMatrix_genericMonodromy` (module
   `Langlands.Correspondence.Laumon.LisseLatticeReductionProof`), the matrix of
   `ρ (genericPathHom U σ)` in `bt` is the matrix of `σ` in `b`, that is `A σ` read in `ℚ̄_ℓ`.
   `genericPathHom U : Gal(K^sep/K) → π₁` is surjective (`genericPathHom_surjective`, module
   `Langlands.Correspondence.Laumon.GenericPathHomSurjective`), so, with a section `s` of it
   (`Function.surjInv`), `A₀ g = A (s g)` is a matrix over `𝒪_E` whose image in `ℚ̄_ℓ` is the
   matrix of `ρ g` in `bt`. As `𝒪_E → ℚ̄_ℓ` is injective (`integersMap_injective`), this
   determines `A₀ g`, so `A₀` is multiplicative, a homomorphism `A₁ : π₁ →* M_n(𝒪_E)`, and
   `A₁ (genericPathHom U σ) = A σ`. Set `A' g = A₁ (toAut (fiber t̄) π g)`.
2. **The reduction has open kernel.** The matrix coefficients of `ρ` are continuous
   (`universalLisseMonodromy_isEquivalenceAt`, `continuous_rep`), so the kernel of
   `residueMatrixHom A₁ : π₁ → GL_n(𝒪_E/𝔪_E)` is open (`isOpen_ker_residueMatrixHom`). By
   `maximalIdeal_le_ker`, `φ` factors through `ψ : 𝒪_E/𝔪_E → Λ` (`Ideal.Quotient.lift`); the
   homomorphism `χ = GL_n(ψ) ∘ residueMatrixHom A₁ : π₁ → GL_n(Λ)` satisfies
   `χ g = (A₁ g).map φ`, and its kernel contains that of `residueMatrixHom A₁`, so it is open.
3. **A Galois cover trivializing `χ`.** `exists_galoisCover_of_isOpen` (module
   `Langlands.AlgebraicGeometry.GaloisCoverOfOpenSubgroup`) gives a Galois cover `c` of `U` with
   finite group `P`, a surjection `ψ' : π₁ → P` with `ker ψ' ≤ ker χ` and a point `x` of the fibre
   of `c` at `t̄` with `g • x = x · (ψ' g)⁻¹`. Then `χ = χ' ∘ ψ'` for `χ' : P → GL_n(Λ)`
   (`MonoidHom.liftOfRightInverse`).
4. **The sheaf `G`.** Let `N = Rep.of (unitsMatrixRep χ')`, the representation of `P` on `Λⁿ` by
   the matrices `χ' γ`, and `G = (c.associatedModuleFunctorOver Λ).obj N`, finite locally constant
   by `GaloisCover.isFiniteLocallyConstantSheaf_associatedModuleFunctorOver`.
5. **The generic Galois module.** As in the proof of `exists_isFiniteLocallyConstant_isLatticeReduction`
   (module `LisseLatticeReductionProof`): `x` comes from a point `p₀ : Spec K^sep ⟶ P` above
   `Spec K^sep ⟶ U` (`exists_genericLift`), `σ` moves `p₀` by `(ψ' (genericPathHom U σ))⁻¹`
   (`galoisOverHom_left_comp_eq`), and in the basis `torsionGenericBasis` the matrix of `σ` is
   `χ' (ψ' (genericPathHom U σ)) = χ (genericPathHom U σ) = (A σ).map φ`
   (`toMatrix_torsionGenericBasis`).
6. **The stalk at `t̄`.** `GaloisCover.stalkEquiv` (module
   `Langlands.AlgebraicGeometry.GaloisCoverStalkAction`), for the point `x` itself, identifies
   `G_t̄` with `Λⁿ`; take the standard basis transported by it. The element `g ∈ π` acts on the
   fibres as `toAut (fiber t̄) π g`, which moves `x` to `x · γ` with
   `γ = (ψ' (toAut (fiber t̄) π g))⁻¹`, so by `GaloisCover.stalkEquiv_galoisAct` it acts on
   `Λⁿ` by `ρ_N(γ⁻¹) = χ' (ψ' (toAut g)) = χ (toAut g) = (A' g).map φ`; its matrix in the
   standard basis is that matrix (`Matrix.mulVec_single_one`).

## Proof of `latticeReductionModelReduction`

Let `X`, `U`, `F`, `E`, `n`, `b`, `A`, `Λ`, `φ` be as in `LatticeReductionModelStatement` and
assume `MonodromyLatticeEulerCharacteristicStatement`. The hypotheses of
`exists_model_of_genericMatrices` hold for `U` in the integral scheme `X.left`: `X.left` is locally
noetherian (`LocallyOfFiniteType.isLocallyNoetherian`) and quasi-compact
(`QuasiCompact.compactSpace_of_compactSpace`), hence noetherian, so `U` is quasi-compact; `X` is
smooth over `k` (`SmoothOfRelativeDimension.smooth`), so `U` is regular (weil-conjectures'
`IsRegular.of_smooth`); `U` is integral (`isIntegral_of_isOpenImmersion`), hence connected. A
fundamental group `π : Type u` at `t̄` exists (weil-conjectures'
`Scheme.FiniteEtale.exists_isFundamentalGroup`). `exists_model_of_genericMatrices` gives `G` and
its generic basis, the second conclusion; `MonodromyLatticeEulerCharacteristicStatement`, applied
to `openOver X U` (the scheme `U` over `k`), the geometric point `t̄` (with `Ω = K^sep`), `π`,
the basis `bt` and matrices `A'` of `F_t̄`, `φ`, `G` and the basis of `G_t̄`, gives the equality of
Euler characteristics.

The finiteness of `k`, the condition `ringChar k ≠ ℓ` and the separatedness of `X` are used only
to apply the comparison hypothesis to `openOver X U`; the relative dimension `1` is used only
through the smoothness of `X`.

## Sources

- A. Grothendieck et al., *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Mathematics 224, Springer (1971); recomposed annotated edition, Documents Mathématiques 3, SMF
  (2003), arXiv:math/0206203v2, `sga1-arxiv-math-0206203v2`, file
  `/home/taskhub/pilot/literature/Grothendieck et al. - SGA 1, Revetements etales et groupe fondamental (recomposed edition, arXiv math-0206203v2).pdf`,
  SHA-256 `8e64218d356456c534eebf996940f0f957e43b54f1a080241debe12cbaf60d3c`; in Exposé V,
  printed page = PDF page − 16. Used: §7, p. 115 (PDF p. 131), finite étale covers of a connected
  scheme and finite continuous `π₁`-sets; Propositions 8.1 and 8.2, p. 117 (PDF p. 133), through
  `genericPathHom_surjective`.

The reduction is not a numbered statement of a source; its steps are the standard passage between
a lattice in an `ℓ`-adic representation of `π₁`, its reduction, and the finite locally constant
sheaf of that reduction.

## Implementation notes

The module removes the instances `CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived` locally, as
`LatticeReductionModelInputs` does, and sets `backward.isDefEq.respectTransparency false` from
the section `Model` on, for the germ computations of the Galois-cover sheaf; the two
`IntegralMatrices` lemmas are elaborated before that option, which breaks the residue-field
computation in `isOpen_ker_residueMatrixHom`.
