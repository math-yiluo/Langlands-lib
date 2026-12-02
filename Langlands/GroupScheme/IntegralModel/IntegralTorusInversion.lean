import Langlands.GroupScheme.IntegralModel.SplitIntegralPoints
import Langlands.GroupScheme.IntegralModel.Iso
import Langlands.GroupScheme.Torus.Lattice
import Langlands.AbelianScheme.RationalBaseChange
import Langlands.GroupScheme.IntegralModel.LieLattice

/-! # Integral automorphisms inverting a split torus and their generic fibres -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- An automorphism of a coordinate split torus that sends each character `m` to `-m` on all
points is the inversion of the torus. -/
theorem splitTorus.eq_neg_of_pointsEquiv {S : Scheme.{u}} {I : Type u} [Fintype I]
    (τ : splitTorus S I ⟶ splitTorus S I)
    (h : ∀ (U : Over S) (x : U ⟶ (splitTorus S I).X) (m : I → ℤ),
      ∏ j, splitTorus.pointsEquiv I U (x ≫ τ.hom.hom) j ^ m j =
        ∏ j, splitTorus.pointsEquiv I U x j ^ (-m j)) :
    τ = CommGroupScheme.groupHom (-𝟙 (splitTorus.commGroupScheme S I)) := by
  classical
  apply hom_ext_points
  intro U x
  have hneg : x ≫ (CommGroupScheme.groupHom
      (-𝟙 (splitTorus.commGroupScheme S I))).hom.hom = x⁻¹ := by
    have h1 := comp_groupHom_zsmul (G := splitTorus.commGroupScheme S I)
      (H := splitTorus.commGroupScheme S I) x (-1) (𝟙 _)
    rw [neg_one_zsmul, zpow_neg_one] at h1
    rw [h1]
    exact congrArg (·⁻¹) (Category.comp_id x)
  rw [hneg]
  apply (splitTorus.pointsEquiv I U).injective
  funext j
  have key : ∀ (g : I → (Γ(U.left, ⊤))ˣ) (c : I → ℤ), (∀ l, l ≠ j → c l = 0) →
      ∏ l, g l ^ c l = g j ^ c j := by
    intro g c hc
    exact Finset.prod_eq_single j (fun l _ hl => by rw [hc l hl, zpow_zero])
      (fun h => absurd (Finset.mem_univ j) h)
  have hj := h U x (Pi.single j 1)
  rw [key _ _ (fun l hl => Pi.single_eq_of_ne hl 1),
    key _ (fun l => -(Pi.single j (1 : ℤ) : I → ℤ) l)
      (fun l hl => by rw [Pi.single_eq_of_ne hl 1, neg_zero])] at hj
  simp only [Pi.single_eq_same, zpow_one, zpow_neg] at hj
  rw [hj, map_inv, Pi.inv_apply]

namespace IntegralModel

variable {A L : Type u} [CommRing A] [IsDomain A] [Field L] [Algebra A L] [IsFractionRing A L]
  {H : GroupScheme (Spec (CommRingCat.of L))} (N : IntegralModel A L H)
  {I : Type u} [Fintype I]

/-- The generic automorphism of an integral automorphism of a model. -/
def genericAut (φ : N.group ≅ N.group) : H ≅ H :=
  N.genericIso.symm ≪≫ (GroupScheme.baseChange (Spec.algebraMap A L)).mapIso φ ≪≫ N.genericIso

/-- An integral automorphism is a model isomorphism for its generic automorphism. -/
def isoOfAut (φ : N.group ≅ N.group) : N.Iso N (N.genericAut φ) where
  iso := φ
  generic_comm := by
    simp only [genericAut, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Iso.hom_inv_id_assoc]

/-- An integral automorphism of a model is a model homomorphism for its generic automorphism. -/
def homOfAut (φ : N.group ≅ N.group) : N.Hom N (N.genericAut φ).hom where
  hom := φ.hom
  generic_comm := (N.isoOfAut φ).generic_comm

/-- If an integral automorphism inverts a coordinate split torus, its generic automorphism
inverts the generic fibre of that torus. -/
theorem genericSplitTorusHom_comp_genericAut (φ : N.group ≅ N.group)
    (i : splitTorus (Spec (CommRingCat.of A)) I ⟶ N.group)
    (hφ : i ≫ φ.hom =
      CommGroupScheme.groupHom (-𝟙 (splitTorus.commGroupScheme (Spec (CommRingCat.of A)) I)) ≫ i) :
    N.genericSplitTorusHom i ≫ (N.genericAut φ).hom =
      CommGroupScheme.groupHom (-𝟙 (splitTorus.commGroupScheme (Spec (CommRingCat.of L)) I)) ≫
        N.genericSplitTorusHom i := by
  let b := Spec.algebraMap A L
  let e := CommGroupScheme.isoOfGroupIso (T := (CommGroupScheme.baseChange b).obj
      (splitTorus.commGroupScheme (Spec (CommRingCat.of A)) I))
    (U := splitTorus.commGroupScheme (Spec (CommRingCat.of L)) I)
    (splitTorus.baseChangeIso b I)
  have hmap : (GroupScheme.baseChange b).map (CommGroupScheme.groupHom
      (-𝟙 (splitTorus.commGroupScheme (Spec (CommRingCat.of A)) I))) =
      CommGroupScheme.groupHom (-𝟙 ((CommGroupScheme.baseChange b).obj
        (splitTorus.commGroupScheme (Spec (CommRingCat.of A)) I))) := by
    have h := (CommGroupScheme.baseChange b).map_neg
      (f := 𝟙 (splitTorus.commGroupScheme (Spec (CommRingCat.of A)) I))
    rw [CategoryTheory.Functor.map_id] at h
    exact congrArg CommGroupScheme.groupHom h
  have hcomm : CommGroupScheme.groupHom e.inv ≫ CommGroupScheme.groupHom
      (-𝟙 ((CommGroupScheme.baseChange b).obj
        (splitTorus.commGroupScheme (Spec (CommRingCat.of A)) I))) =
      CommGroupScheme.groupHom (-𝟙 (splitTorus.commGroupScheme (Spec (CommRingCat.of L)) I)) ≫
        CommGroupScheme.groupHom e.inv := by
    change CommGroupScheme.groupHom (e.inv ≫ (-𝟙 _)) = CommGroupScheme.groupHom ((-𝟙 _) ≫ e.inv)
    rw [Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id, Category.id_comp]
  simp only [genericSplitTorusHom, genericHom, genericAut, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  have hcomm' : (splitTorus.baseChangeIso b I).inv ≫ CommGroupScheme.groupHom
      (-𝟙 ((CommGroupScheme.baseChange b).obj
        (splitTorus.commGroupScheme (Spec (CommRingCat.of A)) I))) =
      CommGroupScheme.groupHom (-𝟙 (splitTorus.commGroupScheme (Spec (CommRingCat.of L)) I)) ≫
        (splitTorus.baseChangeIso b I).inv := hcomm
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc, hφ, Functor.map_comp_assoc, hmap]
  simp only [← Category.assoc]
  rw [hcomm']

section Lie

variable [IsAffineHom H.X.hom]

/-- The differential of the generic automorphism of an integral automorphism, on the image of
the integral Lie module. -/
theorem genericAut_targetMapLinear_lieMap (φ : N.group ≅ N.group) (Z : N.LieModule) :
    Lie.targetMapLinear (N.genericAut φ).hom (CommRingCat.of L)
        (GenericLie.equiv A H (N.lieMap Z)) =
      GenericLie.equiv A H (N.lieMap (Lie.targetMapLinear φ.hom (CommRingCat.of A) Z)) := by
  have h : N.lieMap (Lie.targetMapLinear φ.hom (CommRingCat.of A) Z) =
      GenericLie.map A (N.genericAut φ).hom (N.lieMap Z) :=
    (N.homOfAut φ).lieMap_naturality Z
  rw [h, GenericLie.map_apply, LinearEquiv.apply_symm_apply]

/-- Integral scalars act on the generic Lie algebra through the fraction field. -/
theorem algebraMap_smul_equiv_lieMap (r : A) (Z : N.LieModule) :
    algebraMap A L r • GenericLie.equiv A H (N.lieMap Z) =
      GenericLie.equiv A H (N.lieMap (r • Z)) := by
  rw [LinearMap.map_smul, ← algebraMap_smul (A := L) r (N.lieMap Z), LinearEquiv.map_smul]

/-- Rescaling a trivialization of an integral submodule by a unit rescales the generic image of
its value at `1`. -/
theorem equiv_lieMap_smulOfUnit_trans (W : Submodule (CommRingCat.of A) N.LieModule)
    (e : CommRingCat.of A ≃ₗ[CommRingCat.of A] W) (u : Aˣ) :
    GenericLie.equiv A H (N.lieMap (((LinearEquiv.smulOfUnit u).trans e) 1 : N.LieModule)) =
      algebraMap A L (u : A) • GenericLie.equiv A H (N.lieMap (e 1 : N.LieModule)) := by
  rw [N.algebraMap_smul_equiv_lieMap]
  congr 2
  change ((e ((u : A) • (1 : A))) : N.LieModule) = (u : A) • (e 1 : N.LieModule)
  rw [LinearEquiv.map_smul]
  rfl

end Lie

end IntegralModel

end Langlands.GroupScheme
