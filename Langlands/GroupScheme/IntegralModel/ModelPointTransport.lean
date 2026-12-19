import Langlands.GroupScheme.LocalUnramifiedIntegralCocycle
import Langlands.GroupScheme.Dynamic.BaseChange
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Lie.BaseChange
import Langlands.GroupScheme.IntegralModel.LieLattice

/-! # Generic points of a group as points of the coordinates of an integral model -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

set_option backward.isDefEq.respectTransparency false

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {G H : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G)

section Naturality

variable {L L' : Type u} [CommRing L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [CommRing L'] [Algebra K L'] [Algebra R L'] [IsScalarTower R K L']

/-- The comparison of generic and model points commutes with every change of `K`-algebra
coefficients. -/
theorem modelPointEquiv_map (φ : L →ₐ[K] L') (p : G.affinePoints (CommAlgCat.of K L)) :
    M.modelPointEquiv L' (G.affinePointMap (CommAlgCat.ofHom φ) p) =
      M.group.affinePointMap (CommAlgCat.ofHom (φ.restrictScalars R))
        (M.modelPointEquiv L p) := by
  apply Over.OverMorphism.ext
  rw [modelPointEquiv_left, affinePointMap_apply, affinePointMap_apply, Over.comp_left,
    Over.comp_left, modelPointEquiv_left]
  simp only [Category.assoc]
  rfl

variable {M} in
/-- The comparison of generic and model points is natural for model morphisms. -/
theorem Hom.modelPointEquiv_comp {N : IntegralModel R K H} {f : G ⟶ H} (ψ : M.Hom N f)
    (p : G.affinePoints (CommAlgCat.of K L)) :
    N.modelPointEquiv L (p ≫ f.hom.hom) = M.modelPointEquiv L p ≫ ψ.hom.hom.hom := by
  have h : f ≫ N.genericIso.inv =
      M.genericIso.inv ≫ (GroupScheme.baseChange (Spec.algebraMap R K)).map ψ.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, ψ.generic_comm, Iso.inv_hom_id_assoc]
  have h' := congrArg (fun φ : G ⟶ _ => φ.hom.hom.left) h
  simp only [Grp.comp_hom_hom, Over.comp_left] at h'
  apply Over.OverMorphism.ext
  rw [modelPointEquiv_left, Over.comp_left, Over.comp_left, modelPointEquiv_left]
  change ((p.left ≫ f.hom.hom.left) ≫ _) ≫ _ = _
  rw [Category.assoc p.left, h']
  change (p.left ≫ M.genericIso.inv.hom.hom.left ≫
      ((Over.pullback (Spec.algebraMap R K)).map ψ.hom.hom.hom).left) ≫
        pullback.fst N.group.X.hom (Spec.algebraMap R K) = _
  simp only [Over.pullback_map_left, Category.assoc, pullback.lift_fst]

end Naturality

section Membership

variable (L : Type u) [CommRing L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]

/-- A subgroup functor of the model contains the model point of a generic point whose image
in the generic fibre of the model lies in its base change. -/
theorem modelPointEquiv_mem {Q : SubgroupFunctor M.group}
    (p : G.affinePoints (CommAlgCat.of K L))
    (hp : p ≫ M.genericIso.inv.hom.hom ∈ (Q.baseChange (Spec.algebraMap R K)).carrier
      ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K L)))) :
    M.modelPointEquiv L p ∈
      Q.carrier ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R L))) := by
  rw [SubgroupFunctor.mem_baseChange] at hp
  have hw : (𝟙 _ : ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R L))).left ⟶ _) ≫
      ((Over.map (Spec.algebraMap R K)).obj
        ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K L)))).hom =
      ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R L))).hom := by
    rw [Category.id_comp, Over.map_obj_hom, algSpec_obj_hom, algSpec_obj_hom, Spec.algebraMap,
      ← Spec.map_comp]
    congr 1
    ext x
    exact (IsScalarTower.algebraMap_apply R K L x).symm
  have heq : M.modelPointEquiv L p = Over.homMk _ hw ≫
      baseChangePointsEquiv (Spec.algebraMap R K) M.group _ (p ≫ M.genericIso.inv.hom.hom) := by
    apply Over.OverMorphism.ext
    rw [modelPointEquiv_left]
    change _ = 𝟙 _ ≫ ((p ≫ M.genericIso.inv.hom.hom).left ≫
      pullback.fst M.group.X.hom (Spec.algebraMap R K))
    rw [Category.id_comp, Over.comp_left]
  rw [heq]
  exact Q.comp_mem _ hp

/-- The model point of a generic point of the centralizer of the generic cocharacter lies in
the centralizer of the cocharacter of the model. -/
theorem modelPointEquiv_mem_centralizer (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group)
    (p : G.affinePoints (CommAlgCat.of K L))
    (hp : p ∈ (Dynamic.centralizer
      (Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫ M.genericIso.hom)).carrier
        ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K L)))) :
    M.modelPointEquiv L p ∈ (Dynamic.centralizer χ).carrier
      ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R L))) := by
  refine M.modelPointEquiv_mem L p ?_
  rw [← Dynamic.centralizer_baseChange]
  have h := Dynamic.centralizer_le_comap _ M.genericIso.inv _ hp
  rwa [Dynamic.comp_hom_comp_inv] at h

/-- The model point of a generic point of the dynamic unipotent subgroup of the generic
cocharacter lies in the dynamic unipotent subgroup of the cocharacter of the model. -/
theorem modelPointEquiv_mem_unipotent (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group)
    (p : G.affinePoints (CommAlgCat.of K L))
    (hp : p ∈ (Dynamic.unipotent
      (Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫ M.genericIso.hom)).carrier
        ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K L)))) :
    M.modelPointEquiv L p ∈ (Dynamic.unipotent χ).carrier
      ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R L))) := by
  refine M.modelPointEquiv_mem L p ?_
  rw [← Dynamic.unipotent_baseChange]
  have h := Dynamic.unipotent_le_comap _ M.genericIso.inv _ hp
  rwa [Dynamic.comp_hom_comp_inv] at h

end Membership

section Coordinates

/-- A group-scheme isomorphism identifies the affine points of its source and target. -/
def isoPointEquiv {S : CommRingCat.{u}} {H H' : GroupScheme (Spec S)} (i : H ≅ H')
    (A : CommAlgCat.{u} S) : H.affinePoints A ≃* H'.affinePoints A where
  toFun := H.affinePointsTarget i.hom A
  invFun := H'.affinePointsTarget i.inv A
  left_inv p := by
    change (p ≫ i.hom.hom.hom) ≫ i.inv.hom.hom = p
    rw [Category.assoc, ← Grp.comp_hom_hom, i.hom_inv_id]
    rfl
  right_inv p := by
    change (p ≫ i.inv.hom.hom) ≫ i.hom.hom.hom = p
    rw [Category.assoc, ← Grp.comp_hom_hom, i.inv_hom_id]
    rfl
  map_mul' := map_mul (H.affinePointsTarget i.hom A)

local instance modelTransportAffine : IsAffine M.group.X.left :=
  isAffine_of_isAffineHom M.group.X.hom

/-- The affine points of the model as values of its chosen corepresented point functor. -/
def coordPointEquiv (A : CommAlgCat.{u} (CommRingCat.of R)) :
    M.group.affinePoints A ≃* (AffineCoordinates.functor M.group).obj A :=
  (isoPointEquiv (AffineCoordinates.groupSchemeIso M.group).symm A).trans
    (Corepresented.affinePointsEquiv _ _ A)

theorem coordPointEquiv_naturality {A A' : CommAlgCat.{u} (CommRingCat.of R)} (g : A ⟶ A')
    (x : M.group.affinePoints A) :
    M.coordPointEquiv A' (M.group.affinePointMap g x) =
      (AffineCoordinates.functor M.group).map g (M.coordPointEquiv A x) := by
  change Corepresented.affinePointsEquiv (AffineCoordinates.functor M.group)
    (AffineCoordinates.corepresentation M.group) A'
    (((algSpec (CommRingCat.of R)).map g.op ≫ x) ≫
      (AffineCoordinates.groupSchemeIso M.group).inv.hom.hom) = _
  rw [Category.assoc]
  exact Corepresented.affinePointsEquiv_naturality _ _ g _

theorem coordPointEquiv_mem_centralizer (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group)
    {A : CommAlgCat.{u} (CommRingCat.of R)} (x : M.group.affinePoints A)
    (hx : x ∈ (Dynamic.centralizer χ).carrier ((algSpec (CommRingCat.of R)).obj (op A))) :
    M.coordPointEquiv A x ∈
      Corepresented.affineSubgroups (Dynamic.centralizer (Dynamic.Affine.cocharacter χ)) A := by
  change (Corepresented.affinePointsEquiv (AffineCoordinates.functor M.group)
    (AffineCoordinates.corepresentation M.group) A).symm
      (Corepresented.affinePointsEquiv (AffineCoordinates.functor M.group)
        (AffineCoordinates.corepresentation M.group) A
        (x ≫ (AffineCoordinates.groupSchemeIso M.group).inv.hom.hom)) ∈
      (Dynamic.centralizer (Dynamic.Affine.cocharacter χ)).carrier
        ((algSpec (CommRingCat.of R)).obj (op A))
  rw [MulEquiv.symm_apply_apply]
  exact Dynamic.centralizer_le_comap χ (AffineCoordinates.groupSchemeIso M.group).inv _ hx

theorem coordPointEquiv_mem_unipotent (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group)
    {A : CommAlgCat.{u} (CommRingCat.of R)} (x : M.group.affinePoints A)
    (hx : x ∈ (Dynamic.unipotent χ).carrier ((algSpec (CommRingCat.of R)).obj (op A))) :
    M.coordPointEquiv A x ∈
      Corepresented.affineSubgroups (Dynamic.unipotent (Dynamic.Affine.cocharacter χ)) A := by
  change (Corepresented.affinePointsEquiv (AffineCoordinates.functor M.group)
    (AffineCoordinates.corepresentation M.group) A).symm
      (Corepresented.affinePointsEquiv (AffineCoordinates.functor M.group)
        (AffineCoordinates.corepresentation M.group) A
        (x ≫ (AffineCoordinates.groupSchemeIso M.group).inv.hom.hom)) ∈
      (Dynamic.unipotent (Dynamic.Affine.cocharacter χ)).carrier
        ((algSpec (CommRingCat.of R)).obj (op A))
  rw [MulEquiv.symm_apply_apply]
  exact Dynamic.unipotent_le_comap χ (AffineCoordinates.groupSchemeIso M.group).inv _ hx

variable (L : Type u) [CommRing L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]

/-- Points of the generic group with values in a `K`-algebra `L` as values of the
corepresented point functor of the model at `L`. -/
def modelTransport :
    G.affinePoints (CommAlgCat.of K L) ≃*
      (AffineCoordinates.functor M.group).obj (CommAlgCat.of R L) :=
  (M.modelPointEquiv L).trans (M.coordPointEquiv (CommAlgCat.of R L))

theorem modelTransport_map {L' : Type u} [CommRing L'] [Algebra K L'] [Algebra R L']
    [IsScalarTower R K L'] (φ : L →ₐ[K] L') (p : G.affinePoints (CommAlgCat.of K L)) :
    M.modelTransport L' (G.affinePointMap (CommAlgCat.ofHom φ) p) =
      (AffineCoordinates.functor M.group).map (CommAlgCat.ofHom (φ.restrictScalars R))
        (M.modelTransport L p) := by
  rw [modelTransport, MulEquiv.trans_apply, modelPointEquiv_map, coordPointEquiv_naturality]
  rfl

theorem modelTransport_mem_centralizer (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group)
    (p : G.affinePoints (CommAlgCat.of K L))
    (hp : p ∈ (Dynamic.centralizer
      (Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫ M.genericIso.hom)).carrier
        ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K L)))) :
    M.modelTransport L p ∈ Corepresented.affineSubgroups
      (Dynamic.centralizer (Dynamic.Affine.cocharacter χ)) (CommAlgCat.of R L) :=
  M.coordPointEquiv_mem_centralizer χ _ (M.modelPointEquiv_mem_centralizer L χ p hp)

theorem modelTransport_mem_unipotent (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group)
    (p : G.affinePoints (CommAlgCat.of K L))
    (hp : p ∈ (Dynamic.unipotent
      (Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫ M.genericIso.hom)).carrier
        ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K L)))) :
    M.modelTransport L p ∈ Corepresented.affineSubgroups
      (Dynamic.unipotent (Dynamic.Affine.cocharacter χ)) (CommAlgCat.of R L) :=
  M.coordPointEquiv_mem_unipotent χ _ (M.modelPointEquiv_mem_unipotent L χ p hp)

end Coordinates

section Lie

variable [IsAffineHom G.X.hom]

/-- The model point of the generic Lie kernel point attached by `genericLieEquiv` to a Lie
kernel point of the model over `K` is that point itself. -/
theorem modelPointEquiv_genericLieEquiv (X : Additive (lieKernel M.group K)) :
    M.modelPointEquiv (DualNumber K)
        (Additive.toMul (GenericLie.equiv R G (M.genericLieEquiv X))).val =
      (Additive.toMul X).val := by
  have hq : (Additive.toMul (GenericLie.equiv R G (M.genericLieEquiv X))).val =
      (Lie.affineBaseChangeEquiv R K M.group (DualNumber K)).symm (Additive.toMul X).val ≫
        M.genericIso.hom.hom.hom := rfl
  have h := Lie.affineBaseChangeEquiv_left R K M.group (DualNumber K)
    ((Lie.affineBaseChangeEquiv R K M.group (DualNumber K)).symm (Additive.toMul X).val)
  rw [MulEquiv.apply_symm_apply] at h
  apply Over.OverMorphism.ext
  rw [modelPointEquiv_left, hq, ← Over.comp_left, Dynamic.comp_hom_hom_comp_inv_hom]
  exact h.symm

end Lie

end Langlands.GroupScheme.IntegralModel
