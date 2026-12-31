import Langlands.Ngo.Hitchin.ResidualProduct
import Langlands.Ngo.Hitchin.QuotientSlice
import Langlands.AlgebraicGeometry.Stacks.Proper

/-! # Étale slices for the residual product -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.Stacks
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct.ResidualProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

open Framing
open private Langlands.Ngo.Hitchin.Framing.snd_pullback from Langlands.Ngo.Hitchin.FrameOrbitCover
open private operation operation_apply from Langlands.Ngo.Hitchin.ResidualProduct

variable {S : Scheme.{u}} (R : ResidualProduct S) {U V : Over S}

/-- Translate the local coordinate, keeping the parameter of translation. -/
private def localTranslation (h : V ⟶ R.localGroup.X) : R.localSpace ⊗ V ≅ R.localSpace ⊗ V where
  hom := lift (R.localAction.act (snd _ _ ≫ h) (fst _ _)) (snd _ _)
  inv := lift (R.localAction.act (snd _ _ ≫ h)⁻¹ (fst _ _)) (snd _ _)
  hom_inv_id := by
    simp only [comp_lift, SchemeAction.naturality, GrpObj.comp_inv, lift_snd_assoc,
      lift_fst, lift_snd, ← SchemeAction.act_mul, inv_mul_cancel, SchemeAction.act_one, lift_fst_snd]
  inv_hom_id := by
    simp only [comp_lift, SchemeAction.naturality, lift_snd_assoc, lift_fst, lift_snd,
      ← SchemeAction.act_mul, mul_inv_cancel, SchemeAction.act_one, lift_fst_snd]

/-- A family in the framed group extends by the whole local space. -/
def productSlice (i : U ⟶ R.framed.X) : R.localSpace ⊗ U ⟶ R.space :=
  𝟙 R.localSpace ⊗ₘ i

/-- The change of variables $((y,u),k)\mapsto (k_1 y,(u,k))$. -/
def sliceChange (U : Over S) : (R.localSpace ⊗ U) ⊗ R.group.X ≅ R.localSpace ⊗ (U ⊗ R.group.X) :=
  (α_ _ _ _) ≪≫ R.localTranslation (snd U R.group.X ≫ fst R.localGroup.X R.frames.X)

local notation "orb" => Framing.orbitMap (G := R.framed.toGrp)

theorem slice_factor (i : U ⟶ R.framed.X) :
    letI := R.action
    QuotientObject.sliceOrbit R.group R.space (R.productSlice i) =
      (R.sliceChange U).hom ≫ (𝟙 R.localSpace ⊗ₘ orb i R.shift) := by
  let := R.action
  change lift (snd _ R.group.X) (fst _ _ ≫ R.productSlice i) ≫ operation R = _
  rw [operation_apply]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [productSlice, sliceChange, localTranslation, Iso.trans_hom, Category.assoc,
      tensorHom_fst, Category.comp_id, lift_fst, SchemeAction.naturality,
      associator_hom_fst, associator_hom_snd_snd_assoc]
  · simp only [productSlice, sliceChange, localTranslation, Iso.trans_hom, Category.assoc,
      tensorHom_snd, lift_snd, lift_snd_assoc, Framing.orbitMap, MonObj.comp_mul,
      associator_hom_snd_fst_assoc, associator_hom_snd_snd_assoc]
    exact mul_comm _ _

variable [IsAffineHom R.localGroup.X.hom] [IsAffineHom R.frames.X.hom]
  [Smooth R.localGroup.X.hom] [Smooth R.frames.X.hom]

/-- The product chart controls local finite type even for a non-quasi-compact framed group. -/
theorem locallyOfFiniteType [LocallyOfFiniteType R.localSpace.hom]
    [LocallyOfFiniteType R.framed.X.hom] : LocallyOfFiniteTypeStack R.quotient := by
  let := R.action
  refine ⟨R.space, QuotientObject.chart R.group R.space,
    QuotientObject.chart_isPresentation R.group R.space quotientChartStatement (@Smooth)
      inferInstance, ?_⟩
  unfold space
  rw [Over.tensorObj_hom]
  infer_instance

variable [IsSeparated R.localSpace.hom] [IsSeparated R.framed.X.hom]

/-- Only the action by translation on the framed factor needs a transverse family. -/
theorem deligneMumford_of_orbit (i : U ⟶ R.framed.X)
    (he : Etale (orb i R.shift).left) (hs : Surjective (orb i R.shift).left) :
    IsDeligneMumford R.quotient := by
  let := R.action
  let b := 𝟙 R.localSpace ⊗ₘ orb i R.shift
  have hb : IsPullback (snd R.localSpace (U ⊗ R.group.X)).left b.left (orb i R.shift).left
      (snd R.localSpace R.framed.X).left :=
    (Langlands.Ngo.Hitchin.Framing.snd_pullback (orb i R.shift) R.localSpace).map
      (Over.forget S)
  have : Etale b.left := MorphismProperty.of_isPullback (P := @Etale) hb he
  have : Surjective b.left := MorphismProperty.of_isPullback (P := @Surjective) hb hs
  have : IsIso (R.sliceChange U).hom.left := inferInstanceAs
    (IsIso ((Over.forget S).map (R.sliceChange U).hom))
  apply QuotientObject.deligneMumford_of_slice R.group R.space (R.productSlice i)
  · rw [R.slice_factor i, Over.comp_left]
    infer_instance
  · rw [R.slice_factor i, Over.comp_left]
    infer_instance

/-- A smooth quotient of the framed group with kernel covered étale
surjectively by the shift gives a Deligne–Mumford residual product. -/
theorem deligneMumford_of_kernel {H : GroupScheme S} (f : R.framed.toGrp ⟶ H)
    (q : R.group.X ⟶ (kernel f).X) (h : q ≫ (kernelι f).hom.hom = R.shift)
    [Smooth f.hom.hom.left] [Surjective f.hom.hom.left] [Etale q.left] [Surjective q.left] :
    IsDeligneMumford R.quotient := by
  obtain ⟨U, i, he, hs⟩ := exists_orbitMap_cover f q
  rw [h] at he hs
  exact R.deligneMumford_of_orbit i he hs

end Langlands.Ngo.Hitchin.DiscProduct.ResidualProduct
