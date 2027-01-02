import Langlands.Endoscopy.MW.SemisimpleSlice
import Langlands.Endoscopy.SimultaneousTransfer.RegularSlice
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleSlice

/-! # Semisimple descent via the twisted displacement -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.MW
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer
open Langlands.AlgebraicGeometry.TangentSmoothness Langlands.AlgebraicGeometry.Picard
open private RegularSlice.chart RegularSlice.eval RegularSlice.origin
  RegularSlice.near_image from Langlands.Endoscopy.SimultaneousTransfer.RegularSlice
open private SemisimpleModel.slice_tangent from Langlands.Endoscopy.SimultaneousTransfer.SemisimpleSlice
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {F : Type u} [Field F] {J : GroupScheme (Spec (CommRingCat.of F))} {φ : J ≅ J}

theorem semisimpleSlice : SemisimpleSliceStatement.{u} := by
  intro F _ _ _ J _ _ φ p hJ hφ hp τ U hU
  have : IsTopologicalGroup (rationalPoints J) := rationalPoint_isTopologicalGroup F J
  have : IsAffineHom J.X.hom := hJ.isAffineHom
  obtain ⟨Z, i, hi, hclosed⟩ := endomorphismFixedSubgroup_isClosedRepresentable (adjointAt φ p).hom
  have : IsClosedImmersion i.hom.hom.left := hclosed
  have : IsAffineHom Z.X.hom := hclosed.isAffineHom
  have : Smooth Z.X.hom := affineCartierSmooth F Z hclosed.isAffineHom (by
    rw [← Over.w i.hom.hom]; infer_instance)
  let m : SemisimpleModel φ p := { semisimple := hp, Z := Z, i := i, represents := hi }
  let f := RegularSlice.chart (adjointAt φ p).hom m.i
  let g := snd J.X m.Z.X ≫ m.i.hom.hom
  let x := lift (1 : rationalPoints J) (1 : rationalPoints m.Z)
  have : Smooth (J.X ⊗ m.Z.X).hom := smooth_tensor _ _ hJ.smooth m.smooth
  have ho : x ≫ f = 1 := RegularSlice.origin _ _
  have hg : x ≫ g = 1 := by rw [show x ≫ g = _ from lift_snd_assoc _ _ _, MonObj.one_comp]
  have h := RegularSlice.near_image f g x (SemisimpleModel.slice_tangent hJ hφ m) U (by rwa [hg])
  rw [ho] at h
  have ht : Tendsto (fun y => y * p⁻¹) (𝓝 p) (𝓝 1) := by
    simpa only [mul_inv_cancel] using
      (show Continuous (fun y : rationalPoints J => y * p⁻¹) from
        continuous_id.mul continuous_const).tendsto p
  filter_upwards [ht.eventually h] with y hy
  obtain ⟨z, hz, he⟩ := hy
  have hc : (z ≫ g) ∈ (rationalTwist φ).centralizer p := by
    rw [← (schemeCentralizer J φ p m.Z m.i m.represents).1]
    exact ⟨z ≫ snd J.X m.Z.X, Category.assoc z (snd J.X m.Z.X) m.i.hom.hom⟩
  refine ⟨z ≫ g, hz, hc, ?_, z ≫ fst J.X m.Z.X, ?_⟩
  · let a : rationalPoints J := z ≫ g
    change a⁻¹ * p * (a ≫ φ.hom.hom.hom) = p at hc
    change a⁻¹ * (a * p) * (a ≫ φ.hom.hom.hom) = a * p
    rw [mul_assoc, inv_mul_eq_iff_eq_mul] at hc
    rw [inv_mul_cancel_left, hc]
  · apply mul_right_cancel (b := p⁻¹)
    change ((z ≫ fst _ _)⁻¹ * ((z ≫ g) * p) * ((z ≫ fst _ _) ≫ φ.hom.hom.hom)) * p⁻¹ = _
    rw [← he, RegularSlice.eval, adjointAt, Iso.trans_hom, Grp.comp_hom_hom,
      ← Category.assoc z (fst _ _) _, ← Category.assoc (z ≫ fst _ _) _ _,
      comp_innerIso_hom, constantPoint_self]
    simp only [g, mul_assoc]

end Langlands.Endoscopy.MW
