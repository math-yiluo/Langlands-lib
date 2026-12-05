# Number field models from rational Hecke structures

This module proves `Langlands.Shimura.LevelHecke.NumberFieldModelOfHeckeEmbeddingStatement`
(module `Langlands.Shimura.LevelHeckeNumberFieldModelStatement`) as the theorem
`numberFieldModelOfHeckeEmbedding`, which unpacks the statement and applies
`exists_numberField_model_of_heckeEmbedding`.

## Setting

`G` is a topological group, `U : CompactOpenLevel G` a compact open subgroup, and
`π : Representation ℂ G V` a smooth irreducible complex representation whose space
`V^U = fixedVectors π U.subgroup` of `U`-fixed vectors is nonzero. `heckeOperator π U U g` is
the double coset operator `[U g U]` on `V^U` (module `Langlands.Shimura.LevelHecke`).

## Results

* `span_heckeOperator_eq_top`: if `V^U` is finite-dimensional and nonzero, the operators
  `[U g U]`, `g ∈ G`, span `End_ℂ(V^U)` over `ℂ`.
* `exists_numberField_model_of_heckeEmbedding`: let `K₀` be a number field with an
  `Algebra K₀ ℂ` structure, `M` a finite-dimensional `K₀`-vector space, `T : G → End_{K₀}(M)`,
  and `ι : V^U → ℂ ⊗_{K₀} M` an injective `ℂ`-linear map with
  `ι ([U g U] v) = (1 ⊗ T g)(ι v)`. Then there are a number field `K`, ring homomorphisms
  `ι' : K₀ → K` and `j : K → ℂ` with `j ∘ ι' = (K₀ → ℂ)`, a representation `π_K` of `G` on a
  `K`-vector space `W` in the universe of `V`, and a `ℂ`-linear isomorphism
  `e : ℂ ⊗_K W ≃ V` (scalars through `j`) with `e ∘ (1 ⊗ π_K(h)) = π(h) ∘ e` for all `h`.
* `numberFieldModelOfHeckeEmbedding`: the statement `NumberFieldModelOfHeckeEmbeddingStatement`.

## Proof

1. **Density.** Over an algebraically closed field `k`, an algebra acting on a
   finite-dimensional simple module `P` surjects onto `End_k(P)`: every `k`-endomorphism of
   `P` commutes with `End_A(P) = k` (Schur, `IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed`),
   so the Jacobson density theorem (`jacobson_density`) applied to a basis of `P` realises it
   by an element of the algebra. `V^U` is a simple module over the level Hecke algebra
   `LevelHeckeAlgebra ℂ U.subgroup` (`isSimpleModule_fixedVectors`), the double cosets span
   that algebra (`span_doubleCoset`) and act by `[U g U]` (`doubleCoset_smul`), so the
   `[U g U]` span `End_ℂ(V^U)` (`span_heckeOperator_eq_top`).
2. **Matrices over a finite extension.** `V^U` is finite-dimensional because `ι` is injective.
   Fix a basis `b` of `V^U`, indexed by `I`. The free `K₀`-algebra on `G` maps to the matrices
   `Mat_I(ℂ)` by `g ↦` the matrix of `[U g U]` in `b`, and to `End_{K₀}(M)` by `g ↦ T g`. The
   compatibility `ι ∘ [U g U] = (1 ⊗ T g) ∘ ι` and injectivity of `ι` show that the kernel of
   the second map is contained in the kernel of the first, so both factor through the quotient
   `H` by the kernel of the second map, a finite-dimensional `K₀`-algebra
   (`Ideal.Quotient.liftₐ`). By step 1 the image of `H` spans `Mat_I(ℂ)`, and
   `Langlands.LinearAlgebra.exists_finiteField_matrixAction_of_intertwines_baseChange` gives an
   intermediate field `K₀ ⊆ K ⊆ ℂ` finite over `K₀`, a finite extension `L / K` with a
   `K`-embedding `j : L → ℂ`, matrices `N g ∈ Mat_I(L)` and an invertible `Q ∈ Mat_I(ℂ)` with
   `j(N g) = Q · [U g U]_b · Q⁻¹` for every `g` (`exists_finiteField_heckeMatrices`). Both `K`
   and `L` are number fields (`NumberField.of_module_finite`).
3. **Model from rational Hecke matrices** (`exists_model_of_heckeMatrices`). Regard `V` as an
   `L`-vector space through `j`. The basis `b` transformed by `Q⁻¹` has `L`-span
   `W₀ ⊆ V^U`, an `L`-form of `V^U` stable under every `[U g U]`. Let `P : V → V` be the
   projection onto `V^U` (`fixedProjection`, averaging over `U` modulo the stabiliser of a
   vector, which is open by smoothness). For `w ∈ W₀`, `P (π(g) w) = |U g U / U|⁻¹ [U g U] w`
   (`inv_card_smul_doubleCoset_apply`), hence lies in `W₀`. The map
   `ℂ ⊗_L W₀ → V` is injective (via `TensorProduct.piScalarRight` and injectivity on `V^U`).
   `Langlands.orbitGroundModel_equiv` then shows that the `L`-span of the translates `π(G) W₀`
   is a `G`-stable `L`-subspace `W` with `ℂ ⊗_L W ≅ V`, intertwining `1 ⊗ π|_W` with `π`.
4. **Conclusion.** Take `K := L`, `ι' := (K → L) ∘ (K₀ → K)` and `j`; `j ∘ ι'` equals the given
   embedding of `K₀` because `j` is a `K`-algebra map and `K ⊆ ℂ` is an intermediate field over
   `K₀`.

## Source

This is the algebraic step of the standard argument that the finite part of a cohomological
automorphic representation is defined over a number field (Clozel, *Motifs et formes
automorphes*, §3). The route above, through Jacobson density, a finite trace field and an orbit
span, follows the Library's matrix-model and orbit-model results rather than a particular
printed proof.
