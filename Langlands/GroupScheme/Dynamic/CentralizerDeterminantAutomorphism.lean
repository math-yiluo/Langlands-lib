import Langlands.GroupScheme.Lie.WeightFibreCharacter
import Langlands.GroupScheme.Dynamic.AdjointDeterminantModelIndependence
import Langlands.GroupScheme.Dynamic.CentralizerAdjointAction
import Langlands.GroupScheme.Absolute.RegularCocharacterMaximal
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Dynamic.Functoriality

/-! # Invariance of adjoint determinant characters under compatible automorphisms

An isomorphism `φ : G ≅ G'` whose Lie map carries a stable subspace `V` onto `V'` and a
homomorphism `ψ : M ⟶ M'` with `ψ ≫ l' = l ≫ φ` carry the determinant character of `M'` on
`V'` back to that of `M` on `V`. In particular the weight-fibre characters
`det(Ad_M | 𝔤_β)` and the determinant `δ_U` of a dynamic centralizer on `Lie U(χ)` are fixed by
the automorphisms compatible with the data defining them. -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme

namespace Lie

section Transport

variable {k : Type u} [Field k] {G G' M M' : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom G'.X.hom] [LocallyOfFiniteType G'.X.hom]
  {V : Submodule k (Additive (lieKernel G k))} {V' : Submodule k (Additive (lieKernel G' k))}
  {l : M ⟶ G} {l' : M' ⟶ G'}

/-- The scalar extension of a linear isomorphism `V ≃ V'` given by the Lie map of `f : G ⟶ G'`
is compatible with the embeddings `A ⊗ V → Lie(G)(A)` and `A ⊗ V' → Lie(G')(A)`. -/
theorem subspaceExtension_baseChange_of_targetMap (f : G ⟶ G') (eV : V ≃ₗ[k] V')
    (heV : ∀ v : V, ((eV v : V') : Additive (lieKernel G' k)) = targetMapLinear f k v)
    (A : Type u) [CommRing A] [Algebra k A] (x : A ⊗[k] V) :
    subspaceExtension G' V' A (LinearEquiv.baseChange k A V V' eV x) =
      targetMapLinear f A (subspaceExtension G V A x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    rw [LinearEquiv.baseChange_tmul, subspaceExtension_tmul, subspaceExtension_tmul, map_smul,
      heV, lieKernelTargetLinear_map]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]

/-- Under the hypotheses of `characterRestrict_stableDeterminantCharacter_of_iso`, the operator
of `ψ(m)` on `A ⊗ V'` is the conjugate of the operator of `m` on `A ⊗ V` by the scalar extension
of `V ≃ V'`, so the two operators have the same determinant. -/
theorem det_stableOperator_comp_of_iso (hV : IsAdjointStable G V l)
    (hV' : IsAdjointStable G' V' l') (f : G ⟶ G') (ψ : M ⟶ M') (hψ : ψ ≫ l' = l ≫ f)
    (eV : V ≃ₗ[k] V')
    (heV : ∀ v : V, ((eV v : V') : Additive (lieKernel G' k)) = targetMapLinear f k v)
    (A : Type u) [CommRing A] [Algebra k A] (m : AffinePoints M A) :
    LinearMap.det (stableOperator hV' A (m ≫ ψ.hom.hom)) =
      LinearMap.det (stableOperator hV A m) := by
  let T : A ⊗[k] V ≃ₗ[A] A ⊗[k] V' := LinearEquiv.baseChange k A V V' eV
  have hpts : (m ≫ ψ.hom.hom) ≫ l'.hom.hom = (m ≫ l.hom.hom) ≫ f.hom.hom := by
    have h := congrArg (fun g : M ⟶ G' => g.hom.hom) hψ
    simp only [Grp.comp_hom_hom] at h
    rw [Category.assoc, h, Category.assoc]
  have hop : stableOperator hV' A (m ≫ ψ.hom.hom) =
      (T : A ⊗[k] V →ₗ[A] A ⊗[k] V') ∘ₗ stableOperator hV A m ∘ₗ
        (T.symm : A ⊗[k] V' →ₗ[A] A ⊗[k] V) := by
    apply LinearMap.ext
    intro x
    apply subspaceExtension_injective G' V' A
    obtain ⟨y, rfl⟩ := T.surjective x
    have e1 : subspaceExtension G' V' A (stableOperator hV' A (m ≫ ψ.hom.hom) (T y)) =
        adjoint G' A ((m ≫ ψ.hom.hom) ≫ l'.hom.hom) (subspaceExtension G' V' A (T y)) :=
      subspaceExtension_stableOperator hV' A _ _
    have e2 : subspaceExtension G' V' A (T y) = targetMapLinear f A (subspaceExtension G V A y) :=
      subspaceExtension_baseChange_of_targetMap f eV heV A y
    have e3 : subspaceExtension G' V' A (T (stableOperator hV A m y)) =
        targetMapLinear f A (subspaceExtension G V A (stableOperator hV A m y)) :=
      subspaceExtension_baseChange_of_targetMap f eV heV A _
    have e4 := subspaceExtension_stableOperator hV A m y
    have e5 := adjoint_comp_targetMapLinear f (m ≫ l.hom.hom) (subspaceExtension G V A y)
    have e6 : ((T : A ⊗[k] V →ₗ[A] A ⊗[k] V') ∘ₗ stableOperator hV A m ∘ₗ
        (T.symm : A ⊗[k] V' →ₗ[A] A ⊗[k] V)) (T y) = T (stableOperator hV A m y) := by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [e6, e1, e2, e3, e4, hpts, e5]
  calc LinearMap.det (stableOperator hV' A (m ≫ ψ.hom.hom))
      = LinearMap.det ((T : A ⊗[k] V →ₗ[A] A ⊗[k] V') ∘ₗ stableOperator hV A m ∘ₗ
          (T.symm : A ⊗[k] V' →ₗ[A] A ⊗[k] V)) := congrArg LinearMap.det hop
    _ = LinearMap.det (stableOperator hV A m) := LinearMap.det_conj _ T

/-- **Transport of stable determinant characters along an isomorphism.** Let `φ : G ≅ G'` be an
isomorphism of affine group schemes locally of finite type over a field `k`, `l : M ⟶ G` and
`l' : M' ⟶ G'` homomorphisms from affine group schemes, and `ψ : M ⟶ M'` a homomorphism with
`ψ ≫ l' = l ≫ φ`. If the Lie map of `φ` carries the `M`-stable subspace `V` of `Lie G` onto the
`M'`-stable subspace `V'` of `Lie G'`, then the determinant character of `M'` on `V'` restricts
along `ψ` to the determinant character of `M` on `V`. -/
theorem characterRestrict_stableDeterminantCharacter_of_iso
    [IsAffine M.X.left] [IsAffine M'.X.left]
    (hV : IsAdjointStable G V l) (hV' : IsAdjointStable G' V' l')
    (φ : G ≅ G') (ψ : M ⟶ M') (hψ : ψ ≫ l' = l ≫ φ.hom)
    (hφV : V.map (targetMapLinear φ.hom k) = V') :
    characterRestrict ψ (stableDeterminantCharacter hV') = stableDeterminantCharacter hV := by
  let L := lieKernelLinearEquiv φ k
  have hmap : V.map (L : Additive (lieKernel G k) →ₗ[k] Additive (lieKernel G' k)) = V' := hφV
  let eV : V ≃ₗ[k] V' := (L.submoduleMap V).trans (LinearEquiv.ofEq _ _ hmap)
  have heV : ∀ v : V, ((eV v : V') : Additive (lieKernel G' k)) = targetMapLinear φ.hom k v :=
    fun _ => rfl
  apply rationalCharacters_ext_affinePoints
  intro A p
  have hp : p ≫ (characterRestrict ψ (stableDeterminantCharacter hV')).toMul.hom.hom =
      (p ≫ ψ.hom.hom) ≫ (stableDeterminantCharacter hV').toMul.hom.hom := by
    rw [characterRestrict_apply, Grp.comp_hom_hom, Category.assoc]
  rw [hp]
  apply (Gm.affinePointsEquiv ((algSpec (CommRingCat.of k)).obj (op A)).hom).injective
  rw [stableDeterminantCharacter_affinePoints, stableDeterminantCharacter_affinePoints]
  apply Units.ext
  rw [stableMatrix_det, stableMatrix_det]
  exact det_stableOperator_comp_of_iso hV hV' φ.hom ψ hψ eV heV A p

end Transport

end Lie

section WeightFibre

variable {k : Type u} [Field k] {G M : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom M.X.hom]

/-- **Invariance of the weight-fibre character.** Let `φ : G ≅ G` be an automorphism and
`ψ : M ⟶ M` a homomorphism with `ψ ≫ l = l ≫ φ` that fixes the central split torus:
`a ≫ ψ = a`. Then `ψ` fixes the weight-fibre character `det(Ad_M | 𝔤_β)`. -/
theorem characterRestrict_weightFibreCharacter_of_iso (l : M ⟶ G)
    {A : CommGroupScheme (Spec (CommRingCat.of k))} (a : A.toGrp ⟶ M)
    (hA : IsSplitTorus A.toGrp) (ha : IsCentral a) (β : characterLattice A)
    (φ : G ≅ G) (ψ : M ⟶ M) (hψ : ψ ≫ l = l ≫ φ.hom) (haψ : a ≫ ψ = a) :
    characterRestrict ψ (weightFibreCharacter l a hA ha β) = weightFibreCharacter l a hA ha β := by
  have : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  have hle : (weightSpace (a ≫ l) β).map (Lie.targetMapLinear φ.hom k) ≤
      weightSpace (a ≫ l) β := by
    rintro _ ⟨x, hx, rfl⟩
    have h := targetMapLinear_mem_weightSpace (a ≫ l) φ.hom hx
    have he : (a ≫ l) ≫ φ.hom = a ≫ l := by
      rw [Category.assoc, ← hψ, ← Category.assoc, haψ]
    rw [he] at h
    exact h
  have hφV : (weightSpace (a ≫ l) β).map (Lie.targetMapLinear φ.hom k) =
      weightSpace (a ≫ l) β :=
    Submodule.eq_of_le_of_finrank_eq hle
      (LinearEquiv.finrank_map_eq (lieKernelLinearEquiv φ k) (weightSpace (a ≫ l) β))
  exact Lie.characterRestrict_stableDeterminantCharacter_of_iso _ _ φ ψ hψ hφV

end WeightFibre

namespace Dynamic

/-- **Invariance of `δ_U` under compatible automorphisms.** Let `iZ : Z ⟶ G` and `iU : U ⟶ G`
represent the centralizer and the unipotent subgroup of a cocharacter `χ`, let `φ : G ⟶ G` be a
homomorphism, and let `φZ : Z ⟶ Z` and `φU : U ≅ U` be compatible with it:
`φZ ≫ iZ = iZ ≫ φ` and `φU ≫ iU = iU ≫ φ`. Then `φZ` fixes the determinant character of `Z`
acting on `Lie U` by conjugation. -/
theorem characterRestrict_centralizerDeterminantCharacter_of_iso {R : CommRingCat.{u}}
    {G Z U : GroupScheme (Spec R)} [IsAffineHom U.X.hom] [IsAffine Z.X.left]
    {χ : (Gm (Spec R)).toGrp ⟶ G} {iZ : Z ⟶ G} {iU : U ⟶ G}
    (hZ : (centralizer χ).IsRepresentedBy iZ) (hU : (unipotent χ).IsRepresentedBy iU)
    (φ : G ⟶ G) (φZ : Z ⟶ Z) (φU : U ≅ U) (hφZ : φZ ≫ iZ = iZ ≫ φ)
    (hφU : φU.hom ≫ iU = iU ≫ φ) {d : ℕ} (c : Lie.FiniteCoordinates U d) :
    characterRestrict φZ ((centralizerAdjointAction hZ hU).determinantCharacter c) =
      (centralizerAdjointAction hZ hU).determinantCharacter c := by
  have : Mono iU.hom.hom := hU.1
  have hZ' : φZ.hom.hom ≫ iZ.hom.hom = iZ.hom.hom ≫ φ.hom.hom := by
    have h := congrArg (fun f : Z ⟶ G => f.hom.hom) hφZ
    simpa only [Grp.comp_hom_hom] using h
  have hU' : φU.hom.hom.hom ≫ iU.hom.hom = iU.hom.hom ≫ φ.hom.hom := by
    have h := congrArg (fun f : U ⟶ G => f.hom.hom) hφU
    simpa only [Grp.comp_hom_hom] using h
  apply AutomorphicAction.characterRestrict_determinantCharacter_of_intertwining
  intro T h x
  apply (cancel_mono iU.hom.hom).1
  have key : (centralizerAdjointAction hZ hU).act h x ≫ φU.hom.hom.hom ≫ iU.hom.hom =
      ((centralizerAdjointAction hZ hU).act h x ≫ iU.hom.hom) ≫ φ.hom.hom := by
    rw [hU', Category.assoc]
  rw [Category.assoc, key, centralizerAdjointAction_act_comp, centralizerAdjointAction_act_comp,
    MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp]
  simp only [Category.assoc, hZ', hU']


/-- If an endomorphism `f` of `G` fixes the cocharacter `χ`, it maps the points of a
representative of `U(χ)` back into `U(χ)`. -/
theorem range_comp_le_unipotent {S : Scheme.{u}} {G U : GroupScheme S}
    {χ : (Gm S).toGrp ⟶ G} {iU : U ⟶ G} (hU : (unipotent χ).IsRepresentedBy iU)
    (f : G ⟶ G) (hf : χ ≫ f = χ) : SubgroupFunctor.range (iU ≫ f) ≤ unipotent χ := by
  intro T x hx
  obtain ⟨u, rfl⟩ := SubgroupFunctor.mem_range.1 hx
  have hu : u ≫ iU.hom.hom ∈ (unipotent χ).carrier T := by
    rw [← hU.2]
    exact SubgroupFunctor.mem_range.2 ⟨u, rfl⟩
  have h := unipotent_le_comap χ f T hu
  rw [SubgroupFunctor.mem_comap, hf, Category.assoc] at h
  rw [Grp.comp_hom_hom]
  exact h

/-- If an endomorphism `f` of `G` fixes the cocharacter `χ`, it maps the points of a
representative of `Z(χ)` back into `Z(χ)`. -/
theorem range_comp_le_centralizer_of_fixed {S : Scheme.{u}} {G Z : GroupScheme S}
    {χ : (Gm S).toGrp ⟶ G} {iZ : Z ⟶ G} (hZ : (centralizer χ).IsRepresentedBy iZ)
    (f : G ⟶ G) (hf : χ ≫ f = χ) : SubgroupFunctor.range (iZ ≫ f) ≤ centralizer χ := by
  intro T x hx
  obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.1 hx
  have hz : z ≫ iZ.hom.hom ∈ (centralizer χ).carrier T := by
    rw [← hZ.2]
    exact SubgroupFunctor.mem_range.2 ⟨z, rfl⟩
  have h := centralizer_le_comap χ f T hz
  rw [SubgroupFunctor.mem_comap, hf, Category.assoc] at h
  rw [Grp.comp_hom_hom]
  exact h

/-- The automorphism of a representative `U` of `U(χ)` induced by an automorphism `e` of `G`
fixing `χ`: the factorization of `iU ≫ e` through `iU`. -/
def unipotentAutomorphism {S : Scheme.{u}} {G U : GroupScheme S}
    {χ : (Gm S).toGrp ⟶ G} {iU : U ⟶ G} (hU : (unipotent χ).IsRepresentedBy iU)
    (e : G ≅ G) (he : χ ≫ e.hom = χ) : U ≅ U where
  hom := hU.liftOfLE (iU ≫ e.hom) (range_comp_le_unipotent hU e.hom he)
  inv := hU.liftOfLE (iU ≫ e.inv) (range_comp_le_unipotent hU e.inv ((Iso.comp_inv_eq e).2 he.symm))
  hom_inv_id := hU.hom_ext (by
    rw [Category.assoc, SubgroupFunctor.IsRepresentedBy.liftOfLE_comp, ← Category.assoc,
      SubgroupFunctor.IsRepresentedBy.liftOfLE_comp, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Category.id_comp])
  inv_hom_id := hU.hom_ext (by
    rw [Category.assoc, SubgroupFunctor.IsRepresentedBy.liftOfLE_comp, ← Category.assoc,
      SubgroupFunctor.IsRepresentedBy.liftOfLE_comp, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp])

theorem unipotentAutomorphism_hom_comp {S : Scheme.{u}} {G U : GroupScheme S}
    {χ : (Gm S).toGrp ⟶ G} {iU : U ⟶ G} (hU : (unipotent χ).IsRepresentedBy iU)
    (e : G ≅ G) (he : χ ≫ e.hom = χ) : (unipotentAutomorphism hU e he).hom ≫ iU = iU ≫ e.hom :=
  SubgroupFunctor.IsRepresentedBy.liftOfLE_comp hU _ (range_comp_le_unipotent hU e.hom he)

/-- **`δ_U` is fixed by automorphisms fixing the cocharacter.** Let `e : G ≅ G` be an
automorphism with `χ ≫ e = χ` and `eZ : Z ⟶ Z` a homomorphism with `eZ ≫ iZ = iZ ≫ e`. Then
`eZ` fixes the determinant of `Z` acting on `Lie U(χ)`, evaluated as a morphism to `G_m`. -/
theorem centralizerDeterminantCharacter_invariant {R : CommRingCat.{u}}
    {G Z U : GroupScheme (Spec R)} [IsAffineHom U.X.hom] [IsAffine Z.X.left]
    {χ : (Gm (Spec R)).toGrp ⟶ G} {iZ : Z ⟶ G} {iU : U ⟶ G}
    (hZ : (centralizer χ).IsRepresentedBy iZ) (hU : (unipotent χ).IsRepresentedBy iU)
    (e : G ≅ G) (he : χ ≫ e.hom = χ) (eZ : Z ⟶ Z) (heZ : eZ ≫ iZ = iZ ≫ e.hom)
    {d : ℕ} (c : Lie.FiniteCoordinates U d) :
    eZ ≫ ((centralizerAdjointAction hZ hU).determinantCharacter c).toMul =
      ((centralizerAdjointAction hZ hU).determinantCharacter c).toMul := by
  rw [← characterRestrict_apply, characterRestrict_centralizerDeterminantCharacter_of_iso hZ hU
    e.hom eZ (unipotentAutomorphism hU e he) heZ (unipotentAutomorphism_hom_comp hU e he)]

/-- **The weight-fibre characters of `Z(χ)` are fixed by automorphisms fixing `χ`.** Let
`e : G ≅ G` be an automorphism with `χ ≫ e = χ`, `eZ : Z ⟶ Z` a homomorphism with
`eZ ≫ iZ = iZ ≫ e`, and `a : G_m ⟶ Z` a central factorization of `χ` through `iZ`. Then `eZ`
fixes `det(Ad_Z | 𝔤_β)` for every weight `β` of `G_m`, evaluated as a morphism to `G_m`. -/
theorem weightFibreCharacter_invariant {k : Type u} [Field k]
    {G Z : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom Z.X.hom]
    {χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} {iZ : Z ⟶ G}
    (hZ : (centralizer χ).IsRepresentedBy iZ) (e : G ≅ G) (he : χ ≫ e.hom = χ)
    (eZ : Z ⟶ Z) (heZ : eZ ≫ iZ = iZ ≫ e.hom) (a : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ Z)
    (hA : IsSplitTorus (Gm (Spec (CommRingCat.of k))).toGrp) (ha : IsCentral a)
    (haχ : a ≫ iZ = χ) (β : characterLattice (Gm (Spec (CommRingCat.of k)))) :
    eZ ≫ (weightFibreCharacter iZ a hA ha β).toMul = (weightFibreCharacter iZ a hA ha β).toMul := by
  have haeZ : a ≫ eZ = a :=
    hZ.hom_ext (by rw [Category.assoc, heZ, ← Category.assoc, haχ, he])
  rw [← characterRestrict_apply,
    characterRestrict_weightFibreCharacter_of_iso iZ a hA ha β e eZ heZ haeZ]

end Dynamic

end Langlands.GroupScheme
