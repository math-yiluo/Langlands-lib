import Langlands.Ngo.Hitchin.PicardKernelAffineExtension
import Langlands.Ngo.Hitchin.PicardKernelLocal
import Langlands.Ngo.Hitchin.PicardKernelProduct

/-! # A representation of the stack kernel from its values on affine tests -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Ngo.Hitchin.AffineTest
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin.AffineExtension

variable {Ω : Type u} [CommRing Ω] {Y : Over (Spec (.of Ω))} {J K : CommGroupScheme Y.left}
  {j : J ⟶ K} {G : GroupScheme (Spec (.of Ω))}
  (β : ∀ A : CommAlgCat.{u} Ω, (picardKernel Y j).obj (op (spec A)) ≃ (spec A ⟶ G.X))
  (hnat : ∀ (A A' : CommAlgCat.{u} Ω) (g : spec A' ⟶ spec A)
    (q : (picardKernel Y j).obj (op (spec A))), β A' ((picardKernel Y j).map g.op q) = g ≫ β A q)
  (hthin : ∀ (T : Over (Spec (.of Ω))) (R S : picardKernelFiber Y j T), Subsingleton (R ⟶ S))
  (hmul : ∀ (A : CommAlgCat.{u} Ω) (R S Q : picardKernelFiber Y j (spec A)),
    IsKernelProduct Y j R S Q →
      β A (Quotient.mk _ Q) = β A (Quotient.mk _ R) * β A (Quotient.mk _ S))
  {A₀ : CommAlgCat.{u} Ω} (ε : spec A₀ ≅ G.X)

/-- The class obtained from a point of `G` by pulling back the class classified by `ε`. -/
def pullbackClass {T : Over (Spec (.of Ω))} (f : T ⟶ G.X) : (picardKernel Y j).obj (op T) :=
  (picardKernel Y j).map (f ≫ ε.inv).op ((β A₀).symm ε.hom)

lemma map_pullbackClass {T T' : Over (Spec (.of Ω))} (g : T' ⟶ T) (f : T ⟶ G.X) :
    (picardKernel Y j).map g.op (pullbackClass β ε f) = pullbackClass β ε (g ≫ f) := by
  unfold pullbackClass
  conv_rhs => rw [Category.assoc, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

include hnat in
lemma β_pullbackClass (A : CommAlgCat.{u} Ω) (f : spec A ⟶ G.X) :
    β A (pullbackClass β ε f) = f := by
  rw [pullbackClass, hnat, Equiv.apply_symm_apply, Category.assoc, ε.inv_hom_id,
    Category.comp_id]

include hnat in
lemma pullbackClass_injective (T : Over (Spec (.of Ω))) :
    Function.Injective (pullbackClass β ε (T := T)) := by
  intro f₁ f₂ h
  apply hom_ext
  intro A g
  rw [← β_pullbackClass β hnat ε A (g ≫ f₁), ← β_pullbackClass β hnat ε A (g ≫ f₂),
    ← map_pullbackClass, ← map_pullbackClass, h]

include hnat hthin in
lemma pullbackClass_surjective [IsAffineHom J.toGrp.X.hom] (T : Over (Spec (.of Ω))) :
    Function.Surjective (pullbackClass β ε (T := T)) := by
  intro c
  obtain ⟨f, hf⟩ := exists_glue (T := T) (W := G.X)
    (fun A h => β A ((picardKernel Y j).map h.op c)) (by
      intro A A' g h
      rw [← hnat, op_comp, Functor.map_comp, ConcreteCategory.comp_apply])
  refine ⟨f, picardKernel_ext Y j hthin _ _ fun A g => ?_⟩
  rw [map_pullbackClass, hf]
  apply (β A).injective
  rw [β_pullbackClass β hnat]

include hnat hthin in
/-- Points of `G` classify classes of the stack kernel on every test scheme. -/
def pointEquiv [IsAffineHom J.toGrp.X.hom] (T : Over (Spec (.of Ω))) :
    (T ⟶ G.X) ≃ (picardKernel Y j).obj (op T) :=
  Equiv.ofBijective (pullbackClass β ε)
    ⟨pullbackClass_injective β hnat ε T, pullbackClass_surjective β hnat hthin ε T⟩

include hnat hthin in
lemma pointEquiv_symm_map [IsAffineHom J.toGrp.X.hom] {T T' : Over (Spec (.of Ω))}
    (g : T' ⟶ T) (q : (picardKernel Y j).obj (op T)) :
    (pointEquiv β hnat hthin ε T').symm ((picardKernel Y j).map g.op q) =
      g ≫ (pointEquiv β hnat hthin ε T).symm q := by
  obtain ⟨f, rfl⟩ := (pointEquiv β hnat hthin ε T).surjective q
  rw [Equiv.symm_apply_apply]
  change (pointEquiv β hnat hthin ε T').symm ((picardKernel Y j).map g.op
    (pullbackClass β ε f)) = _
  rw [map_pullbackClass]
  exact (pointEquiv β hnat hthin ε T').symm_apply_apply (g ≫ f)

include hnat hthin in
lemma pointEquiv_symm_spec [IsAffineHom J.toGrp.X.hom] (A : CommAlgCat.{u} Ω)
    (q : (picardKernel Y j).obj (op (spec A))) :
    (pointEquiv β hnat hthin ε (spec A)).symm q = β A q := by
  apply (pointEquiv β hnat hthin ε (spec A)).injective
  rw [Equiv.apply_symm_apply]
  apply (β A).injective
  change β A q = β A (pullbackClass β ε (β A q))
  rw [β_pullbackClass β hnat]

set_option maxHeartbeats 2000000 in
include hmul in
lemma mul_comm_spec [IsAffineHom J.toGrp.X.hom] (A : CommAlgCat.{u} Ω) (a b : spec A ⟶ G.X) :
    a * b = b * a := by
  obtain ⟨qa, rfl⟩ := (β A).surjective a
  obtain ⟨qb, rfl⟩ := (β A).surjective b
  induction qa using Quotient.inductionOn with | h R => ?_
  induction qb using Quotient.inductionOn with | h S => ?_
  obtain ⟨Q, hQ⟩ := KernelProduct.exists_isKernelProduct Y j R S
  obtain ⟨Q', hQ'⟩ := KernelProduct.exists_isKernelProduct Y j S R
  rw [← hmul A R S Q hQ, ← hmul A S R Q' hQ']
  obtain ⟨i⟩ := KernelProduct.nonempty_iso_swap Y j hQ hQ'
  exact congrArg (β A) (Quotient.sound ⟨i⟩)

include hmul in
/-- The group law of `G` is commutative, since kernel products in both orders agree. -/
lemma isCommMonObj [IsAffineHom J.toGrp.X.hom] : IsCommMonObj G.X :=
  (isCommMonObj_iff_isMulCommutative _).2 fun _ =>
    { is_comm := ⟨fun x y => hom_ext fun A g => by
        rw [MonObj.comp_mul, MonObj.comp_mul]
        exact mul_comm_spec β hmul A _ _⟩ }

/-- `G` as a commutative group scheme. -/
def group [IsAffineHom J.toGrp.X.hom] : CommGroupScheme (Spec (.of Ω)) where
  toGrp := G
  comm := isCommMonObj β hmul

set_option maxHeartbeats 2000000 in
/-- The stack kernel is represented by the points of `G`. -/
def represents [IsAffineHom J.toGrp.X.hom] :
    picardKernel Y j ≅ (schemeYoneda (Spec (.of Ω))).obj (group β hmul).X :=
  NatIso.ofComponents (fun V =>
    ((pointEquiv β hnat hthin ε V.unop).symm.trans Equiv.ulift.{u + 1, u}.symm).toIso) (by
    intro U V f
    apply ConcreteCategory.hom_ext
    intro q
    have h := pointEquiv_symm_map β hnat hthin ε f.unop q
    change ULift.up.{u + 1, u} ((pointEquiv β hnat hthin ε (unop V)).symm
        ((picardKernel Y j).map f q)) =
      ULift.up.{u + 1, u} (f.unop ≫ (pointEquiv β hnat hthin ε (unop U)).symm q)
    exact congrArg ULift.up.{u + 1, u} h)

lemma kernelValue_represents [IsAffineHom J.toGrp.X.hom] {T : Over (Spec (.of Ω))}
    (R : picardKernelFiber Y j T) :
    kernelValue Y j (represents β hnat hthin hmul ε) R =
      (pointEquiv β hnat hthin ε T).symm (Quotient.mk _ R) :=
  rfl

set_option maxHeartbeats 2000000 in
/-- The representation of the stack kernel by `G`. -/
def representation [IsAffineHom J.toGrp.X.hom] (hG : IsAffineHom G.X.hom)
    (hGf : LocallyOfFiniteType G.X.hom) : PicardKernelRepresentation Y j where
  group := group β hmul
  affine := hG
  finiteType := hGf
  represents := represents β hnat hthin hmul ε
  thin := hthin
  product T R S := by
    obtain ⟨Q, hQ⟩ := KernelProduct.exists_isKernelProduct Y j R S
    refine ⟨Q, hQ, ?_⟩
    rw [kernelValue_represents, kernelValue_represents, kernelValue_represents]
    apply hom_ext
    intro A g
    rw [MonObj.comp_mul, ← pointEquiv_symm_map, ← pointEquiv_symm_map, ← pointEquiv_symm_map,
      pointEquiv_symm_spec, pointEquiv_symm_spec, pointEquiv_symm_spec, picardKernel_map_mk,
      picardKernel_map_mk, picardKernel_map_mk]
    exact hmul A _ _ _ (KernelProduct.isKernelProduct_reindex Y j g hQ)

lemma point_representation [IsAffineHom J.toGrp.X.hom] (hG : IsAffineHom G.X.hom)
    (hGf : LocallyOfFiniteType G.X.hom) {T : Over (Spec (.of Ω))} (R : picardKernelFiber Y j T) :
    (representation β hnat hthin hmul ε hG hGf).point R =
      (pointEquiv β hnat hthin ε T).symm (Quotient.mk _ R) :=
  kernelValue_represents β hnat hthin hmul ε R

lemma point_representation_spec [IsAffineHom J.toGrp.X.hom] (hG : IsAffineHom G.X.hom)
    (hGf : LocallyOfFiniteType G.X.hom) (A : CommAlgCat.{u} Ω) (F : picardKernelFiber Y j (spec A)) :
    (representation β hnat hthin hmul ε hG hGf).point F = β A (Quotient.mk _ F) :=
  (point_representation β hnat hthin hmul ε hG hGf F).trans
    (pointEquiv_symm_spec β hnat hthin ε A _)

end AffineExtension

set_option maxHeartbeats 2000000 in
/-- A representation of the stack kernel exists as soon as its classes on affine tests are
naturally and multiplicatively the points of an affine group scheme of finite type. -/
theorem picardKernelAffineExtension : PicardKernelAffineExtensionStatement.{u} := by
  intro Ω _ Y J K j hJ G hG hGf β hnat hthin hmul
  have := hJ
  have := hG
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨A₀, ⟨ε⟩⟩ := exists_iso_of_isAffine G.X
  refine ⟨AffineExtension.representation β hnat hthin hmul ε hG hGf, Iso.refl _, fun A F => ?_⟩
  exact (congrArg (· ≫ _) (AffineExtension.point_representation_spec β hnat hthin hmul ε hG hGf
    A F)).trans (Category.comp_id _)

end Langlands.Ngo.Hitchin
