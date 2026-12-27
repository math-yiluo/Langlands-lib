import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRayExponential
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactGrades
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallCartanVolume
import Langlands.Representation.RealReductive.ParabolicRefinementNilradical

/-! # Opposite unipotent images of a split wall chart -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.LinearLieGroup Module
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P T : ParabolicPair R} {F : Type*} [RCLike F]

/-- Upper coordinate and both unipotent ranges of a homomorphism from the split group. -/
structure RootImages (φ : SL2.G F →* G) (A B : Set G) : Prop where
  embedding : Topology.IsEmbedding fun x => φ (sl2Upper x)
  upper : Set.range (fun x => φ (sl2Upper x)) = A
  lower : Set.range (fun x => φ (sl2Lower x)) = B

namespace RootImages

variable {φ : SL2.G F →* G} {A B : Set G} (h : RootImages φ A B)

omit [IsTopologicalGroup G] in
include h in
theorem map (δ : G ≃* G) (hd : Topology.IsEmbedding δ) :
    RootImages (δ.toMonoidHom.comp φ) (δ '' A) (δ '' B) := by
  refine ⟨hd.comp h.embedding, ?_, ?_⟩
  · rw [← h.upper, ← Set.range_comp]
    rfl
  · rw [← h.lower, ← Set.range_comp]
    rfl

theorem conj (g : G) : Topology.IsEmbedding (MulAut.conj g) := by
  let e : G ≃ₜ G := ⟨(MulAut.conj g).toEquiv,
    (continuous_const.mul continuous_id).mul continuous_const,
    (continuous_const.mul continuous_id).mul continuous_const⟩
  exact e.isEmbedding

include h in
theorem crossing (a : WeylLift S P) (b : WeylLift S T)
    {α : Dual ℝ S.splitPart} (ha : α ∈ a.positiveDirections)
    (he : b.positiveDirections = RootArrangement.cross a.positiveDirections α)
    (hu : A = R.expSet (a.ratio b).inverseLift.reverseSpace)
    (hl : B = MulAut.conj (a.ratio b).rep⁻¹ '' R.expSet (a.ratio b).reverseSpace) :
    RootImages ((MulAut.conj a.rep⁻¹).toMonoidHom.comp φ) (S.rayExp α) (S.rayExp (-α)) := by
  have e := h.map (MulAut.conj a.rep⁻¹) (conj _)
  have hc : (fun x => MulAut.conj a.rep⁻¹ (MulAut.conj (a.ratio b).rep⁻¹ x)) =
      MulAut.conj b.rep⁻¹ := by
    funext x
    change a.rep⁻¹ * ((b.rep * a.rep⁻¹)⁻¹ * x * ((b.rep * a.rep⁻¹)⁻¹)⁻¹) * (a.rep⁻¹)⁻¹ =
      b.rep⁻¹ * x * (b.rep⁻¹)⁻¹
    group
  rwa [hu, hl, WeylLift.ratio_inverse, a.rayExp_cross b ha he, Set.image_image,
    hc, a.rayExp_cross_neg b ha he] at e

end RootImages

namespace SplitRadical

variable {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q}
  {ι : SL2.G F →ₜ* P.zeroLeviSubgroup} (p : SplitRadical ι Q)

open private rootSpace_transport from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanOppositeRepresentatives

private theorem reverse_eq (w : WeylLift Q Q)
    (hm : Q.nilradical.map (P.zeroLevi.ad w.rep⁻¹) = Q.oppositePair.nilradical) :
    w.ambient.reverseSpace = Q.nilradical := by
  have hi : Q.nilradical ≤ (P.refinement Q).nilradical := by
    rw [P.refinement_nilradical]
    exact le_sup_left
  have ht : Q.nilradical ≤ w.ambient.reverseSpace := by
    intro X hX
    refine ⟨hi hX, ?_⟩
    change R.ad w.ambient.rep⁻¹ X ∈ (P.refinement Q).oppositeNilradical
    rw [← ParabolicPair.nilradical_oppositePair]
    have hy : P.zeroLevi.ad w.rep⁻¹ X ∈ Q.oppositePair.nilradical := by
      rw [← hm]
      exact ⟨_,hX,rfl⟩
    obtain ⟨Y,he⟩ := (Wall.cartanLinear Q).surjective ⟨_,hy⟩
    have h := congrArg Subtype.val he
    change -P.zeroLevi.dagger Y = P.zeroLevi.ad w.rep⁻¹ X at h
    rw [P.zeroLevi_dagger] at h
    have hz := (Wall.cartanLinear (P.refinement Q) ⟨_,hi Y.property⟩).property
    rw [Wall.cartanLinear_coe] at hz
    change -R.dagger (Y : 𝔸) ∈ (P.refinement Q).oppositePair.nilradical at hz
    rw [h] at hz
    exact hz
  have hf : P.nilradical ≤ w.ambient.forwardSpace := by
    intro X hX
    have ho : P.nilradical ≤ (P.refinement Q).nilradical := by
      rw [P.refinement_nilradical]
      exact le_sup_right
    exact ⟨ho hX, ho (P.ad_mem_nilradical (P.leviSubgroup_le_inducingSubgroup
      (P.leviSubgroup.inv_mem w.rep.property.1)) hX)⟩
  apply le_antisymm _ ht
  intro X hX
  have hx := hX.1
  rw [P.refinement_nilradical] at hx
  obtain ⟨Y,hY,Z,hZ,rfl⟩ := Submodule.mem_sup.mp hx
  have hr : Z ∈ w.ambient.reverseSpace := by
    simpa using w.ambient.reverseSpace.sub_mem hX (ht hY)
  have hz := Submodule.disjoint_def.mp w.ambient.disjoint_forward_reverse Z (hf hZ) hr
  rwa [hz, add_zero]

include p in
theorem ambient_reverse (hQ : Q.IsMinimal) (hw : ι sl2Weyl = w.rep) :
    w.ambient.reverseSpace = Q.nilradical :=
  reverse_eq w (p.maps_nilradical hQ hw)

include p in
theorem ambient_reverse_inverse (hQ : Q.IsMinimal) (hw : ι sl2Weyl = w.rep) :
    w.ambient.inverseLift.reverseSpace = Q.nilradical := by
  have e : w.ambient.inverseLift = w.inverseLift.ambient := WeylLift.eq_of_rep rfl
  rw [e]
  apply reverse_eq
  have hh : w.split.symm.dualMap p.root = -p.root :=
    neg_eq_iff_eq_neg.mp (p.unique hQ (p.opposite hw p.root_positive)).symm
  have hs : w.inverseLift.split.symm.dualMap p.root = -p.root := by
    change w.split.dualMap p.root = -p.root
    apply w.split.symm.dualMap.injective
    rw [map_neg, hh, neg_neg]
    ext X
    rw [LinearEquiv.dualMap_apply, LinearEquiv.dualMap_apply, LinearEquiv.apply_symm_apply]
  rw [← p.rootSpace_eq hQ, rootSpace_transport, hs, p.opposite_rootSpace_eq hQ]

private theorem upper_lower (x : F) :
    sl2Weyl * sl2Lower x = sl2Upper (-x) * sl2Weyl := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sl2Upper, sl2Lower, sl2Weyl]

include p in
theorem upper_range : Set.range (fun x => (ι (sl2Upper x) : G)) = R.expSet Q.nilradical := by
  have hl : Q.nilradical ≤ R.lieAlgebra.toSubmodule := by
    have hi : Q.nilradical ≤ (P.refinement Q).nilradical := by
      rw [P.refinement_nilradical]
      exact le_sup_left
    exact hi.trans (iSup₂_le fun _ _ _ h => ((P.refinement Q).mem_rootSpace.mp h).1)
  have hex (X : Q.nilradical) : ((Q.nilradicalExpHomeomorph X : P.zeroLeviSubgroup) : G) =
      R.exp ⟨_,hl X.property⟩ := by
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    have := moduleNormedRing_completeSpace 𝔸
    apply R.toUnits_injective
    rw [← P.zeroLevi_toUnits_apply, Q.toUnits_nilradicalExpHomeomorph]
    apply Units.ext
    rw [coe_expUnit, R.coe_toUnits_exp]
  ext g
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨X,hX⟩ := Q.nilradicalExpHomeomorph.surjective (p.coord x)
    refine ⟨⟨_,hl X.property⟩,X.property,?_⟩
    rw [← hex, hX, p.coe_coord]
  · rintro ⟨X,hX,rfl⟩
    obtain ⟨x,hx⟩ := p.coord.surjective (Q.nilradicalExpHomeomorph ⟨X,hX⟩)
    refine ⟨x, ?_⟩
    change (ι (sl2Upper x) : G) = _
    rw [← p.coe_coord, hx, hex]

include p in
theorem images (hQ : Q.IsMinimal) (hw : ι sl2Weyl = w.rep) :
    RootImages (P.zeroLeviSubgroup.subtype.comp ι.toMonoidHom)
      (R.expSet w.ambient.inverseLift.reverseSpace)
      (MulAut.conj w.ambient.rep⁻¹ '' R.expSet w.ambient.reverseSpace) := by
  rw [p.ambient_reverse hQ hw, p.ambient_reverse_inverse hQ hw]
  refine ⟨?_, p.upper_range, ?_⟩
  · have h : (fun x => (ι (sl2Upper x) : G)) =
        Subtype.val ∘ Subtype.val ∘ p.coord := by funext x; rw [← p.coe_coord]; rfl
    change Topology.IsEmbedding fun x => (ι (sl2Upper x) : G)
    rw [h]
    exact Topology.IsEmbedding.subtypeVal.comp
      (Topology.IsEmbedding.subtypeVal.comp p.coord.isEmbedding)
  · have he (x : F) : (ι (sl2Lower x) : G) = MulAut.conj w.ambient.rep⁻¹ (ι (sl2Upper (-x)) : G) := by
      have hh := congrArg ι (upper_lower x)
      rw [map_mul, map_mul, hw] at hh
      change _ = (w.rep : G)⁻¹ * _ * ((w.rep : G)⁻¹)⁻¹
      rw [inv_inv, mul_assoc, ← Subgroup.coe_mul, ← hh, Subgroup.coe_mul, inv_mul_cancel_left]
    rw [← p.upper_range]
    ext g
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,⟨-x,rfl⟩,(he x).symm⟩
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      have ht := he (-x)
      rw [neg_neg] at ht
      exact ⟨-x,ht⟩

end SplitRadical
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
