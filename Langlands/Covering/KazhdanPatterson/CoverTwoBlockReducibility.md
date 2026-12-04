# Reducibility of a two-block induction on a cover (Renard VII.1.3)

Module `Langlands.Covering.KazhdanPatterson.CoverTwoBlockReducibility`.

Let `σ` be a central two-cocycle on `GL_r(F)` with values in the `n`-th roots of unity, over a nonarchimedean local field with `(n : F) ≠ 0`. Let `D` be an open local splitting, which gives `σ.Extension` its topology. For sets of simple roots `I ⊆ K`, write `i^K_I = kpLeviInduction σ D hn hIK` and `r^K_I = kpLeviJacquet σ D hn hIK` for normalized induction and the Jacquet functor between the covered standard Levis `M̃_I ⊆ M̃_K`, and `Ũ_J = kpStandardUnipotent σ D hn J` for the lifted radical of a standard parabolic subgroup. Write `ᵍρ` for the conjugate `Aubert.General.conjugationFunctor g hg` of a representation `ρ` of `M̃_I` by an element `g` with `x ∈ M̃_I ↔ g⁻¹ x g ∈ M̃_I`. `KPWeylAssociate σ I I g` states that `g` projects to a permutation matrix.

From the section `Normalizer` on, `r = s + 1`, `I = univ.erase a` is the two-block shape `maximalShape a` with blocks of sizes `a + 1` and `s - a`, and `i(ρ)` is the induction to the covered Levi of all simple roots. The other notation (`χ_α`, `α₁`, `α₂`, `z_b = kpFundamentalCentralLevi σ ϖ b`, `N = |ϖ ^ n|`) is that of `CoverTwoBlockStrictConstituent`.

## Declarations

Weyl intertwiners (section `WeylIntertwiners`):

- `exists_kpLeviInduction_jacquet_filtration_weyl`: let `ρ, ρ'` be irreducible representations of `M̃_I`, with `ρ'` cuspidal. The geometric-lemma filtration of `r^K_I i^K_I ρ'` has pieces whose spaces of intertwiners to `ρ` have length at most one. A piece with a nonzero intertwiner to `ρ` is full and comes with `g ∈ M̃_K` such that:
  - `g` projects to a permutation matrix and normalizes `M̃_I`;
  - `ᵍρ' ≅ ρ`.

  Distinct full pieces have conjugating elements in distinct cosets of `M̃_I`.
- `exists_weyl_conjugate_iso_of_kpLeviInduction_hom_ne_zero`: a nonzero intertwiner `i^K_I ρ' → i^K_I ρ`, with `ρ'` cuspidal, gives such a `g ∈ M̃_K` with `ᵍρ' ≅ ρ`.
- `kpLeviInduction_endomorphism_eq_smul_id_of_weyl`: suppose that every `g ∈ M̃_K` that projects to a permutation matrix, normalizes `M̃_I` and satisfies `ᵍρ ≅ ρ` lies in `M̃_I`. Then every endomorphism of `i^K_I ρ`, for `ρ` irreducible and cuspidal, is a scalar.

Equal blocks (section `Normalizer`):

- `size_eq_of_weyl_normalizer`: if `g` projects to a permutation matrix, normalizes `M̃_I` and does not lie in `M̃_I`, then `a + 1 = s - a`.

The Hermitian exchange on the Levi of all simple roots (section `Wrapper`):

- `smoothRep_iso_hom_injective` and `smoothRep_iso_hom_surjective`: the underlying map of an isomorphism of smooth representations is bijective.
- `kp_hermitian_exchange_levi` restates `kp_hermitian_exchange` for representations `Y` of the covered Levi `M̃_univ` of all simple roots, with the strict exponent hypothesis read as eigenvalue bounds on the covered-Levi Jacquet modules of `Y`. Its hypotheses are those of `kp_hermitian_exchange`:
  - `ϖ` is a uniformizing element;
  - `ρ` is an irreducible cuspidal representation of a covered standard Levi `M̃_I`;
  - `χ` is a smooth character of `M̃_I` with real values;
  - `χ` is trivial on the center of the cover and on `Ũ_J ∩ M̃_I` for every `J ⊂ I`;
  - `ρ ⊗ χ` has a unitary central character;
  - `Y` is irreducible, and for every `b`, every eigenvalue of `z_b` on the Jacquet module `r^univ_{univ.erase b} Y` has norm `< 1`.

  Let `Y` be an irreducible subrepresentation of `i(ρ)` with these bounds. Then there is a nonzero intertwiner `i(ρ ⊗ χ ⊗ χ) → i(ρ)`. If instead `Y` is an irreducible quotient with these bounds, there is a nonzero intertwiner `i(ρ) → i(ρ ⊗ χ ⊗ χ)`.

Real block determinant characters and the two blocks (sections `RealPowerAlgebra` and `MaximalShapeSums`):

- The character `χ_α` satisfies `χ_{α+β} = χ_α χ_β`, `χ_0 = 1` and `χ_{-(α+α)}(x) = χ_α(x)⁻²`, and it takes real values (`coveredLeviBlockRealPowerCharacter_add`, `coveredLeviBlockRealPowerCharacter_zero`, `coveredLeviBlockRealPowerCharacter_neg_add_self`, `conj_coveredLeviBlockRealPowerCharacter`).
- `maximalShape_index_cases`, `size_maximalShapeFirst`, `size_maximalShapeSecond` and `sum_size_maximalShape_mul` describe the two blocks and the weighted sum `∑ i, size i * α i = (a + 1) α₁ + (s - a) α₂`.

Conjugation and linear automorphisms (section `Conjugate`, for a subgroup `M` of a topological group):

- `exists_linearEquiv_of_conjugate_twist_iso`: an isomorphism `ᵍ(A ⊗ χ ⊗ χ) ≅ A` gives a linear automorphism `T` of `A` with `T (A x v) = χ(x)⁻² • A (g x g⁻¹) (T v)`.
- `exists_linearEquiv_of_conjugate_iso_twist`: an isomorphism `ᵍA ≅ A ⊗ χ ⊗ χ` gives the same with `g⁻¹` in place of `g`.
- `exists_linearEquiv_of_conjugate_iso`: an isomorphism `ᵍA ≅ A` gives `T` with `T (A x v) = A (g x g⁻¹) (T v)`.
- `not_mem_of_linearEquiv_conj`: suppose `T (ρ x v) = μ x • ρ (g x g⁻¹) (T v)` on a nonzero representation `ρ`, and some central `z ∈ M` acts by a scalar with `μ z ≠ 1`. Then `g ∉ M`.

The two cases (sections `Reducible`, `Unitary` and `Core`):

- `exists_weyl_iso_of_not_isIrreducible_kpTwoBlock`, **the non-unitary case, a Weyl intertwiner**: let `ϖ` be a uniformizing element with `ϖ ^ n ≠ 1` and `0 < N < 1`. Let `ρ` be an irreducible cuspidal representation of `M̃_I` whose twist by `χ_α` has a unitary central character, with `(a + 1) α₁ + (s - a) α₂ = 0` and `α₁ ≠ 0`. If `i(ρ)` is reducible, there is `g` that projects to a permutation matrix and normalizes `M̃_I`, with `ᵍ(ρ ⊗ χ_α ⊗ χ_α) ≅ ρ` or `ᵍρ ≅ ρ ⊗ χ_α ⊗ χ_α`.
- `coe_coveredLeviBlockRealPowerCharacter_kpFundamentalCentralLevi`: `χ_β(z_a) = (N ^ (a + 1)) ^ β₁`.
- `kpTwoBlock_reducible_of_ne`, **the non-unitary case**: under the same hypotheses, `a + 1 = s - a`. Moreover, there are `g` normalizing `M̃_I` with `g ∉ M̃_I`, real exponents `β` and a linear automorphism `T` of `ρ` with `T (ρ x v) = χ_β(x) • ρ (g x g⁻¹) (T v)`.
- `exists_weyl_iso_of_not_isIrreducible_unitary`, **the unitary case**: let `ρ` be an irreducible cuspidal representation of a covered standard Levi `M̃_I` with a unitary central character. If `i(ρ)` is reducible, there is `g` with `ᵍρ ≅ ρ` that projects to a permutation matrix, normalizes `M̃_I` and does not lie in `M̃_I`.
- `kpTwoBlock_reducible_core`, **Renard VII.1.3 on a covered two-block Levi**: let `ρ` be an irreducible cuspidal representation of `M̃_I` whose twist by `χ_α` has a unitary central character, with `(a + 1) α₁ + (s - a) α₂ = 0`. Let `ϖ` be a uniformizing element with `ϖ ^ n ≠ 1` and `0 < N < 1`. If `i(ρ)` is reducible, then `a + 1 = s - a`. Moreover, there are `g` normalizing `M̃_I` with `g ∉ M̃_I`, real exponents `β` and a linear automorphism `T` of `ρ` with `T (ρ x v) = χ_β(x) • ρ (g x g⁻¹) (T v)`.

## Proofs

For the Weyl intertwiners, the published geometric lemma `kpLeviCuspidalGeometricLemma` with `J = I` gives the filtration. Its non-full pieces vanish, since a proper subset of `I` has fewer simple roots. Each full piece is isomorphic to a conjugate `ᵍρ'`, whose intertwiners to `ρ` have length at most one (`kpLevi_length_hom_le_one`) and are zero unless `ᵍρ' ≅ ρ` (`Schur.length_hom_eq_zero_of_not_equiv`). Frobenius reciprocity (`kpLeviInductionHomEquiv`) identifies intertwiners `i^K_I ρ' → i^K_I ρ` with intertwiners `r^K_I i^K_I ρ' → ρ`, whose length is at most the sum over the pieces (`HomSpace.length_le_sum`). Under the hypothesis of the endomorphism lemma, only the at most one full piece with conjugating element in `M̃_I` contributes. So `End(i^K_I ρ)` has length at most one, and every endomorphism is a multiple of the identity (`HomSpace.exists_smul_eq_of_length_le_one`).

For `size_eq_of_weyl_normalizer`, apply `fundamentalDiagonal_conj_cases` with `b = a`. In the first case `g` gives the conjugate of `z_a` the same diagonal as `1`, so `inv_mul_mem_kpStandardLevi_of_fundamentalDiagonal` puts `g` in `M̃_I`, which is excluded. The second case is `a + 1 = s - a`.

For `kp_hermitian_exchange_levi`, pull `Y` back to the cover along `kpWholeLeviEquiv σ D`. Transfer the strict exponents by `kpStrictJacquetExponents_of_levi_eigen`, apply `kp_hermitian_exchange`, and transport the morphisms along `kpCoverInductionWholeLeviIso`.

For the conjugation lemmas, `T` is the underlying linear map of the isomorphism, read through `Aubert.General.conjugationEquiv` with `g⁻¹ (g x g⁻¹) g = x`. For `not_mem_of_linearEquiv_conj`, if `g ∈ M`, then `g z g⁻¹ = z` and the relation at `z` gives `c • T v = μ z • c • T v` for all `v`, so `μ z = 1`.

For `exists_weyl_iso_of_not_isIrreducible_kpTwoBlock`, the steps are as follows.
- The weighted sum condition makes `χ_α` trivial on the center of the cover (`coveredLeviBlockRealPowerCharacter_eq_one_onCenter_of_weighted_sum_zero`). The character is trivial on the standard radicals and real-valued, and `ρ` has central character `ω = c · χ_α⁻¹`.
- A reducible `i(ρ)` has an invariant subspace `S ≠ ⊥, ⊤`. Since `α₁ ≠ 0`, the numbers `E_A, E_B` differ (`rpow_pow_mul_rpow_pow_eq_one`, `rpow_pow_ne_one`). So `isIrreducible_subrepresentation_quotient_kpTwoBlock` makes `S` and `i(ρ) / S` irreducible.
- `exists_strict_side` makes one of them strictly contracting, and `kp_hermitian_exchange_levi` gives a nonzero intertwiner between `i(ρ ⊗ χ_α ⊗ χ_α)` and `i(ρ)`, in one of the two directions.
- `exists_weyl_conjugate_iso_of_kpLeviInduction_hom_ne_zero` gives the Weyl element. The twist `ρ ⊗ χ_α ⊗ χ_α` is cuspidal by `isKPStandardCuspidal_twist`.

For `kpTwoBlock_reducible_of_ne`, let `β = -(α + α)`, so that `χ_α(x)⁻² = χ_β(x)`. The conjugation lemmas give `T` for `g`, or for `g⁻¹` in the second alternative. The element `z_a` is central in `M̃_I` and acts on `ρ` by a scalar, by the unitary central character of the twist. Moreover, `χ_β(z_a) = (N ^ (a + 1)) ^ β₁ ≠ 1`, because `β₁ = -2 α₁ ≠ 0` (`rpow_pow_ne_one`). So `not_mem_of_linearEquiv_conj` gives `g ∉ M̃_I`, and `size_eq_of_weyl_normalizer` gives `a + 1 = s - a`.

For `exists_weyl_iso_of_not_isIrreducible_unitary`, the steps are as follows.
- `ρ` is admissible (`isAdmissible_of_isKPStandardCuspidal`) and unitarizable (`kpLeviCuspidal_unitarizable_of_unitaryCentralCharacter`).
- The induction `kpCoverInduction σ D hn I ρ` to the whole cover is admissible (`Aubert.General.normalizedInductionFunctor_obj_isAdmissible`) and unitarizable (`Aubert.General.normalizedInductionFunctor_obj_isUnitarizable_of_compactSpace`), with the parabolic hypotheses as in `kp_hermitian_exchange`.
- It is therefore semisimple (`admissibleUnitarySemisimplicity`) and reducible, so it has a non-scalar endomorphism (`Aubert.General.RepresentedParabolic.exists_nonscalar_endomorphism_of_semisimple`).
- Transported along `kpCoverInductionWholeLeviIso`, this endomorphism contradicts `kpLeviInduction_endomorphism_eq_smul_id_of_weyl` unless the required `g` exists.

For `kpTwoBlock_reducible_core`, if `α₁ ≠ 0`, this is `kpTwoBlock_reducible_of_ne`. Otherwise the weighted sum gives `α₂ = 0`, so `α = 0`, the central character of `ρ` itself is unitary, and the unitary case gives `g` with `ᵍρ ≅ ρ` and `g ∉ M̃_I`. Then `exists_linearEquiv_of_conjugate_iso` and `size_eq_of_weyl_normalizer` give the claim with `β = 0`.

## Sources

Renard, *Représentations des groupes réductifs p-adiques* (French version of 9 July 2026), Theorem VII.1.3 and its proof, printed pp. 224–226. If `i_P^G ρ` is reducible for an irreducible supercuspidal `ρ` of a maximal standard Levi `M`, then the nontrivial element `w` of `W(M, *)` satisfies `w·M = M`, and `ρ^w = ρ ψ` for an unramified character `ψ` of `M` with positive real values. The proof first twists by an unramified character of `G` to make the central character of `i_P^G ρ` unitary. It then distinguishes the cases where the central character of `ρ` on `A_M` is unitary, or contracting, or expanding. Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Proposition 6.10, printed p. 1081, apply Renard's VII.1.3 to the covers of `GL_r`.

The module follows Renard's proof with three differences.
- Weyl elements are elements of the cover that project to permutation matrices. On a two-block shape, a Weyl element normalizing `M̃_I` without lying in it exists only for blocks of equal size. This replaces Renard's comparison of the parabolics `P` and `P'`.
- In the non-unitary case, the Hermitian exchange gives a nonzero intertwiner between `i(ρ ⊗ χ_α²)` and `i(ρ)`, and the geometric lemma turns it into a Weyl conjugation, without first computing the Jacquet modules of the two constituents.
- In the unitary case, the non-scalar endomorphism of the semisimple induction is excluded through the self-intertwiners of `i(ρ)`. The Library note `notes/errata/renard-vii13-mutual-hom.md` explains why the Hom dimensions between `π` and `π'` that Renard uses do not by themselves exclude semisimplicity, and that the endomorphisms of each induction do.
