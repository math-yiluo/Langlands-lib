# Invariance of adjoint determinant characters under compatible automorphisms

Module `Langlands.GroupScheme.Dynamic.CentralizerDeterminantAutomorphism`.

The determinant of a representation does not change under conjugation by a linear isomorphism.
This module records the consequences for the determinant characters of the adjoint
representation used in the Library: determinant characters on stable subspaces of `Lie G`, the
weight-fibre characters `det(Ad_M | 𝔤_β)`, and the determinant `δ_U` of a dynamic centralizer
acting on `Lie U(χ)`. Each is fixed by the automorphisms compatible with the data that define it.

## Results

- `Lie.characterRestrict_stableDeterminantCharacter_of_iso`: let `k` be a field, `φ : G ≅ G'` an
  isomorphism of affine group schemes locally of finite type over `k`, `l : M ⟶ G` and
  `l' : M' ⟶ G'` homomorphisms from affine group schemes over `k`, and `ψ : M ⟶ M'` a
  homomorphism with `ψ ≫ l' = l ≫ φ`. Let `V ⊆ Lie G` and `V' ⊆ Lie G'` be `k`-subspaces stable
  under `M` and `M'` respectively (`IsAdjointStable`), and assume that the Lie map
  `Lie.targetMapLinear φ k` carries `V` onto `V'`. Then

  `characterRestrict ψ (stableDeterminantCharacter hV') = stableDeterminantCharacter hV`,

  i.e. `det(Ad(l'(ψ(m))) | V') = det(Ad(l(m)) | V)` for every point `m` of `M`.
- `characterRestrict_weightFibreCharacter_of_iso`: let `l : M ⟶ G`, `a : A ⟶ M` a central
  homomorphism from a split torus and `β` a character of `A`. If `φ : G ≅ G` and `ψ : M ⟶ M`
  satisfy `ψ ≫ l = l ≫ φ` and `a ≫ ψ = a`, then `ψ` fixes the weight-fibre character:
  `characterRestrict ψ (weightFibreCharacter l a hA ha β) = weightFibreCharacter l a hA ha β`.
- `Dynamic.characterRestrict_centralizerDeterminantCharacter_of_iso`: let `iZ : Z ⟶ G` and
  `iU : U ⟶ G` represent the centralizer `Z(χ)` and the unipotent subgroup `U(χ)` of a
  cocharacter `χ` of a group scheme `G` over `Spec R`, with `Z` affine and `U → Spec R` affine.
  If `φ : G ⟶ G`, `φZ : Z ⟶ Z` and `φU : U ≅ U` satisfy `φZ ≫ iZ = iZ ≫ φ` and
  `φU ≫ iU = iU ≫ φ`, then `φZ` fixes the determinant of `Z` acting on `Lie U` by conjugation,
  in any finite coordinates `c` on `Lie U`:
  `characterRestrict φZ (δ_U) = δ_U` with `δ_U = (centralizerAdjointAction hZ hU).determinantCharacter c`.

The main application is to an automorphism `e : G ≅ G` fixing the cocharacter (`χ ≫ e = χ`):

- `Dynamic.range_comp_le_unipotent`: if `f : G ⟶ G` satisfies `χ ≫ f = χ`, then the points of
  `iU ≫ f` lie in `U(χ)`.
- `Dynamic.range_comp_le_centralizer_of_fixed`: the same for the centralizer. If `f : G ⟶ G`
  satisfies `χ ≫ f = χ`, then the points of `iZ ≫ f` lie in `Z(χ)`, so `iZ ≫ f` factors through
  `iZ`.
- `Dynamic.unipotentAutomorphism hU e he : U ≅ U`: the automorphism of the representative `U`
  induced by `e`, namely the factorization of `iU ≫ e` through `iU`
  (`SubgroupFunctor.IsRepresentedBy.liftOfLE`). The inverse is the factorization of `iU ≫ e⁻¹`.
  `Dynamic.unipotentAutomorphism_hom_comp` records the compatibility with `iU`.
- `Dynamic.centralizerDeterminantCharacter_invariant`: if `e : G ≅ G` satisfies `χ ≫ e = χ`
  and `eZ : Z ⟶ Z` satisfies `eZ ≫ iZ = iZ ≫ e`, then
  `eZ ≫ δ_U.toMul = δ_U.toMul`.
- `Dynamic.weightFibreCharacter_invariant`: over a field, with `e` and `eZ` as above and a
  central `a : G_m ⟶ Z` with `a ≫ iZ = χ`, every weight-fibre character of `Z` is fixed:
  `eZ ≫ (weightFibreCharacter iZ a hA ha β).toMul = (weightFibreCharacter iZ a hA ha β).toMul`.

The homomorphism `eZ` is a hypothesis in these two statements.

Two auxiliary results support the first statement:

- `Lie.subspaceExtension_baseChange_of_targetMap`: if a linear isomorphism `eV : V ≃ V'` is
  given by the Lie map of `f : G ⟶ G'`, then its scalar extension `A ⊗ V ≃ A ⊗ V'` is compatible
  with the embeddings `A ⊗ V → Lie(G)(A)` and `A ⊗ V' → Lie(G')(A)` and the Lie map of `f` over
  `A`.
- `Lie.det_stableOperator_comp_of_iso`: under the hypotheses of the first statement, for every
  `k`-algebra `A` and every `A`-point `m` of `M`, the operators of `ψ(m)` on `A ⊗ V'` and of `m`
  on `A ⊗ V` have the same determinant.

## Proof

For the first statement, the Lie map of `φ` restricts to a linear isomorphism `eV : V ≃ V'`,
built from `lieKernelLinearEquiv φ k` (`LinearEquiv.submoduleMap` followed by
`LinearEquiv.ofEq`). Let `T = A ⊗ eV`. The compatibility of `T` with the embeddings into
`Lie(G)(A)` and `Lie(G')(A)` is checked on pure tensors (`lieKernelTargetLinear_map`). Since `φ`
is a homomorphism it intertwines the adjoint actions (`adjoint_comp_targetMapLinear`), and
`ψ ≫ l' = l ≫ φ` then gives `T ∘ Ad(l(m)) = Ad(l'(ψ(m))) ∘ T` on `A ⊗ V`. This identity is
checked after the injective embedding of `A ⊗ V'` into `Lie(G')(A)`
(`subspaceExtension_injective`, `subspaceExtension_stableOperator`). Hence the operator of
`ψ(m)` is `T ∘ (operator of m) ∘ T⁻¹`, and `LinearMap.det_conj` equates the determinants.
Rational characters of an affine group scheme are determined by their values on points over
`k`-algebras (`rationalCharacters_ext_affinePoints`), and those values are the determinants of
the operators (`stableDeterminantCharacter_affinePoints`, `stableMatrix_det`).

For the weight-fibre character, the Lie map of `φ` sends the weight space `𝔤_β` of `A` acting
through `a ≫ l` into the weight space for `a ≫ l ≫ φ = a ≫ ψ ≫ l = a ≫ l`
(`targetMapLinear_mem_weightSpace`). It is injective, so the image has the same dimension
(`LinearEquiv.finrank_map_eq`) and therefore equals `𝔤_β` (`Submodule.eq_of_le_of_finrank_eq`).
The first statement then applies.

For `δ_U`, the Library theorem
`AutomorphicAction.characterRestrict_determinantCharacter_of_intertwining` reduces the claim to
the intertwining identity `φZ(z) · φU(u) · φZ(z)⁻¹ = φU(z u z⁻¹)` on points. After composing
with the monomorphism `iU`, this is `φ(z) φ(u) φ(z)⁻¹ = φ(z u z⁻¹)`
(`centralizerAdjointAction_act_comp`, `MonObj.mul_comp`, `GrpObj.inv_comp`).

For the automorphism `e` fixing `χ`: a point `u` of `U(χ)` maps to a point of `U(χ ≫ e) = U(χ)`
(`Dynamic.unipotent_le_comap`). This gives `Dynamic.range_comp_le_unipotent`. The same argument
with `Dynamic.centralizer_le_comap` gives `Dynamic.range_comp_le_centralizer_of_fixed`. The first
gives the lifts
of `iU ≫ e` and `iU ≫ e⁻¹` through `iU`. They are mutually inverse because `iU` is a
monomorphism (`SubgroupFunctor.IsRepresentedBy.hom_ext`). For the weight-fibre character,
`a ≫ eZ = a` holds because both sides agree after `iZ`: `a ≫ iZ ≫ e = χ ≫ e = χ = a ≫ iZ`. The
two invariance statements are the restriction statements above, rewritten with
`characterRestrict_apply`.
