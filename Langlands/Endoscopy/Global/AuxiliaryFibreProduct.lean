import Langlands.Stabilization.Geometric.GlobalMaps
import Langlands.GroupScheme.ZExtensionMorphismDominationProof
import Langlands.GroupScheme.Torus.CentralExtensionSplit

/-! # The actual fibre product of two auxiliary z-extensions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Global.AuxiliaryFibreProduct

universe u
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

section Components

variable [NumberField F] {H Q : GlobalKGroup F}

/-- A distinguished component of a central extension, viewed over the specified
base via `e`. The torus and the inclusion are those of the global kernel. -/
def componentExtension (q : GlobalCentralExtension H Q) (i : H.Index)
    (e : (Q.component (q.index i)).G ≅ G) (hG : IsConnectedReductive G)
    (hπ : IsIso (H.component i).π) : ZExtension G where
  Z := q.globalKernel.Z
  H := (H.component i).G
  i := q.globalKernel.embed i
  p := q.map i ≫ e.hom
  isZExtension := by
    have hd : HasSimplyConnectedDerivedGroup (H.component i).G :=
      ⟨(H.component i).der, (H.component i).d, (H.component i).derived,
        (H.component i).cover.isSimplyConnected.of_iso (asIso (H.component i).π).symm⟩
    refine ⟨q.globalKernel.induced, q.globalKernel.closed i, q.globalKernel.central i,
      ?_, (H.component i).reductive, hG, hd⟩
    have h := (q.quotient i).comp_iso e
    rw [← q.kernel_eq] at h
    exact h

end Components

open ZExtensionPullback

variable (z t : ZExtension G)

set_option maxHeartbeats 800000 in
/-- The common z-extension with the specified product kernel. -/
def fibre : ZExtension G where
  Z := CommGroupScheme.prod z.Z t.Z
  H := group z t (𝟙 G)
  i := inclusion z t (𝟙 G)
  p := projection z t (𝟙 G)
  isZExtension := by
    have hT : IsInducedTorus (kernelGroup z t) :=
      IsInducedTorus.of_product_iso (Iso.refl _) z.isZExtension.induced t.isZExtension.induced
    have : IsAffineHom (group z t (𝟙 G)).X.hom := affine z t (𝟙 G)
    have hR : IsConnectedReductive (group z t (𝟙 G)) :=
      IsConnectedReductive.of_torusKernel (inclusion z t (𝟙 G)) (inclusion_closed z t (𝟙 G))
        hT.isTorus (quotient z t (𝟙 G)) z.isZExtension.target_reductive
    have : Surjective (first z t (𝟙 G)).hom.hom.left := (first_fppf z t (𝟙 G)).2.1
    exact ⟨hT, inclusion_closed z t (𝟙 G), inclusion_central z t (𝟙 G), quotient z t (𝟙 G),
      hR, z.isZExtension.target_reductive,
      HasSimplyConnectedDerivedGroup.of_centralSurjection hR z.isZExtension.source_reductive
        (first z t (𝟙 G)) (first_kernel_central z t (𝟙 G)) z.isZExtension.derived_simplyConnected⟩

/-- The projection to the first auxiliary group. -/
abbrev left : (fibre z t).H ⟶ z.H := first z t (𝟙 G)

/-- The projection to the second auxiliary group. -/
abbrev right : (fibre z t).H ⟶ t.H := second z t (𝟙 G)

theorem left_comp : left z t ≫ z.p = (fibre z t).p := rfl

theorem right_comp : right z t ≫ t.p = (fibre z t).p := by
  exact (second_comp z t (𝟙 G)).trans (Category.comp_id _)

theorem isPullback : IsPullback (left z t) (right z t) z.p t.p := by
  have h : IsPullback (left z t) (right z t) (z.p ≫ 𝟙 G) t.p :=
    IsPullback.of_hasPullback _ _
  rwa [Category.comp_id] at h

theorem kernel_left :
    CommGroupScheme.groupHom (CommGroupScheme.prodFst z.Z t.Z) ≫ z.i =
      (fibre z t).i ≫ left z t :=
  (inclusion_first z t (𝟙 G)).symm

theorem kernel_right :
    CommGroupScheme.groupHom (CommGroupScheme.prodSnd z.Z t.Z) ≫ t.i =
      (fibre z t).i ≫ right z t :=
  (inclusion_second z t (𝟙 G)).symm

end Langlands.Endoscopy.Global.AuxiliaryFibreProduct
