# Lattice reductions of lisse `ℓ`-adic sheaves exist

This module proves `LisseLatticeReductionStatement` of the module
`Langlands.Correspondence.Laumon.LisseTorsionModelInputs`, whose Markdown page explains the
statement and its role.

## The statement

Let `k` be a finite field, `ℓ` a prime different from the characteristic of `k`, `X` a smooth
integral curve over `k` (smooth of relative dimension `1`, locally of finite type, separated and
quasi-compact over `Spec k`, with `X` integral) and `U` a nonempty open of `X`; let
`K = K(X)` and `K^sep` its separable closure.

1. Every lisse `ℓ`-adic sheaf `F` on `U` has a finite locally constant lattice reduction: a
   finite field `Λ` with `ringChar Λ = ℓ` and a finite locally constant étale sheaf `F₀` of
   `Λ`-modules on `U` with `IsLatticeReduction Λ U ℓ F F₀`. That is, for a finite extension `E`
   of `ℚ_ℓ` inside `ℚ̄_ℓ`, a ring map `φ : 𝒪_E → Λ`, bases of the generic monodromy
   `genericMonodromy X.left U ℓ F` of `F` and of the generic Galois module
   `torsionGenericMonodromy Λ U F₀` of `F₀` with the same number `n` of elements, and matrices
   `A σ ∈ M_n(𝒪_E)`, `σ ∈ Gal(K^sep/K)`, the matrix of `σ` is `A σ` read in `ℚ̄_ℓ` on the first
   and `A σ` reduced by `φ` on the second.
2. For every finite field `Λ` with `ringChar Λ = ℓ`, the constant sheaf
   `constantTorsionSheaf Λ U` is finite locally constant and a lattice reduction of
   `ProEtale.LisseSheaf.unit ℓ`.

The statement is not a numbered statement of the sources: it is the stable-lattice step of the
construction of a torsion model. Laumon 1987 (`laumon-1987-fourier-weil`), (2.1.2) and Remarque
(2.1.2.1), p. 152, gives the local case of the underlying description, for the Galois group of a
henselian trait: an `ℓ`-adic representation is defined over a finite extension of `ℚ_ℓ`.

## Main results

**`exists_isFiniteLocallyConstant_isLatticeReduction`.** Clause 1 for a nonempty open `U` of an
integral scheme `C` such that `U` is locally Noetherian, quasi-compact, regular and connected.

**`lisseLatticeReduction : LisseLatticeReductionStatement`.** For the curve, these hypotheses
hold: `X` is locally Noetherian (locally of finite type over a field,
`LocallyOfFiniteType.isLocallyNoetherian`) and quasi-compact
(`QuasiCompact.compactSpace_of_compactSpace`), hence Noetherian, so its open `U` is
quasi-compact; `U` is smooth over `k`, hence regular (weil-conjectures' `IsRegular.of_smooth`);
and `U` is integral (`isIntegral_of_isOpenImmersion`), hence irreducible and connected. Clause 2
is `constantTorsionSheaf_isFiniteLocallyConstant_isLatticeReduction` of the module
`Langlands.Correspondence.Laumon.ConstantLatticeReduction`. The finiteness of `k`, the
relative dimension, separatedness and `ℓ ≠ char k` are not used.

## Proof of clause 1

Let `Ω̄` be the algebraic closure of `K^sep` and `t̄ : Spec Ω̄ ⟶ Spec K ⟶ U` the geometric
generic point (`fieldGeometricPoint` followed by `curveGenericPoint C U`). The fundamental group
`π₁(U, t̄)` is `Aut (fiber t̄)`, and weil-conjectures' universal monodromy of lisse sheaves on `U`
(`ProEtale.universalLisseMonodromy ℓ U K^sep`) makes the stalk `F_t̄` a representation of it with
continuous matrix coefficients (`universalLisseMonodromy_isEquivalenceAt`, `continuous_rep`).

1. **Integral matrices.** `IntegralMatrices.exists_integral_matrices_isOpen_ker` (module
   `Langlands.Correspondence.Laumon.IntegralMonodromyMatrices`) gives a finite extension `L` of
   `ℚ_ℓ`, a basis `b_U` of `F_t̄` and `A : π₁(U, t̄) →* M_n(𝒪_L)` giving the matrices of the
   monodromy in `b_U`, such that the reduction `π₁(U, t̄) → GL_n(𝒪_L/𝔪_L)` has open kernel.
   Take `Λ = 𝒪_L/𝔪_L`, lifted to `Type (u + 1)`: a finite field (weil-conjectures'
   `PadicAlgCl.finite_residueField_integers`) of characteristic `ℓ`
   (`IntegralMatrices.ringChar_residueField`), and `χ : π₁(U, t̄) → GL_n(Λ)` the reduction.
2. **A Galois cover trivializing `χ`.** `ker χ` is open, so `exists_galoisCover_of_isOpen`
   (module `Langlands.AlgebraicGeometry.GaloisCoverOfOpenSubgroup`) gives a Galois cover `c` of
   `U` with finite group `P`, a surjection `φ : π₁(U, t̄) → P` with `ker φ ≤ ker χ` and a point
   `x` of the fibre of `c` at `t̄` with `g • x = x · (φ g)⁻¹`. Then `χ = χ' ∘ φ` for
   `χ' : P → GL_n(Λ)` (`MonoidHom.liftOfRightInverse`).
3. **The sheaf `F₀`.** `unitsMatrixRep χ'` is the representation of `P` on `Λⁿ` by the matrices
   `χ' γ` (`unitsMatrixRep_apply`), and `F₀` is its associated module sheaf
   `(c.associatedModuleFunctorOver Λ).obj (Rep.of (unitsMatrixRep χ'))`. It is finite locally
   constant by `GaloisCover.isFiniteLocallyConstantSheaf_associatedModuleFunctorOver` (module
   `Langlands.AlgebraicGeometry.GaloisCoverModuleFiber`).
4. **The `ℓ`-adic side** (section `AdicSide`). `genericPathHom U` is the homomorphism
   `Gal(K^sep/K) → π₁(U, t̄)` through `π₁(Spec K, Spec Ω̄)` (`fieldGaloisToAut`, then weil-conjectures'
   `pullbackPathHom`). The generic monodromy of `F` is the monodromy of the pullback of `F` to
   `Spec K` on its stalk at `Spec Ω̄`, identified with `F_t̄` by weil-conjectures'
   `upperStarStalkLinearEquiv`. By the compatibility of the universal monodromy with pullback
   (`isCompatible_universalLisseMonodromy`), in the transported basis `σ` acts by the matrix of
   `genericPathHom U σ` in `b_U` (`toMatrix_genericMonodromy`), that is by
   `A (genericPathHom U σ)` read in `ℚ̄_ℓ`.
5. **The torsion side** (sections `GenericLift` and `TorsionSide`). The point `x` of the fibre
   at `t̄` comes from a point `p₀ : Spec K^sep ⟶ P` above `Spec K^sep ⟶ Spec K ⟶ U`
   (`exists_genericLift`, using the Library's `existsUnique_specMap_comp_left`). If
   `genericPathHom U σ` moves `x` by `γ`, then `σ` moves `p₀` by `γ`
   (`galoisOverHom_left_comp_eq`: both `Spec σ ≫ p₀` and `p₀ ≫ γ` lie in the fibre at
   `Spec K^sep ⟶ U` and agree after composition with `Spec Ω̄ ⟶ Spec K^sep`, by
   `pullbackPathHom_fieldGaloisToAut_smul_left` and the Library's `fieldGaloisLift_algebraMap`;
   such points are determined by that composite, `left_injective_of_specMap_comp`). By step 2,
   `γ = (φ (genericPathHom U σ))⁻¹`. The basis `torsionGenericBasis` of the generic Galois module
   of `F₀` is the standard basis of `Λⁿ` transported by `GaloisCover.genericFiberEquiv` (module
   `Langlands.AlgebraicGeometry.GaloisCoverGenericModule`), and
   `GaloisCover.genericFiberEquiv_fiberRepresentation` shows that `σ` acts by the matrix
   `χ' (φ (genericPathHom U σ)) = χ (genericPathHom U σ)` (`toMatrix_torsionGenericBasis`), the
   reduction of `A (genericPathHom U σ)`.

Hence `F₀` is a lattice reduction of `F` with `E = L`, `φ` the reduction `𝒪_L → Λ` and
`A σ = A (genericPathHom U σ)`.

## Implementation notes

The file sets `backward.isDefEq.respectTransparency false`, as does
`Langlands.AlgebraicGeometry.GaloisCoverGenericModule`, whose germ computations it uses.
