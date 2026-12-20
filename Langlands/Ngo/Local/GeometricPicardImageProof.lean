import Langlands.Ngo.Local.GeometricPicardImage
import Langlands.Ngo.Local.GeometricPicardProof
import Langlands.Ngo.Local.AuxiliaryArcImageProof

/-! # Identification of the geometric component image -/

noncomputable section
universe u q z

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.ActionStabilizer

namespace Langlands.Ngo.Local

set_option maxHeartbeats 3200000 in
/-- The component image of the actual regular centralizer in the auxiliary group. -/
theorem geometricPicardImage : GeometricPicardImageStatement.{u,q,z} := by
  intro K _ _ G _ p hp b hb χ hχ ε hε a ha D c
  obtain ⟨hs, hcomm, e, he, hm, hA, hS, hj, hH, hP, hex, hall⟩ :=
    geometricPicard.{u,q,z} p hp b hb χ hχ ε hε a ha
  let J : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K D.datum))) :=
    { toGrp := regularCentralizer b ε, comm := hcomm }
  have : IsAffine (toralBase K p.rootDatum).left := by
    change IsAffine (Spec (CommRingCat.of (toralInvariants K p.rootDatum)))
    infer_instance
  have hJ : IsAffine J.toGrp.X.left := isAffine_of_isAffineHom (regularCentralizer b ε).X.hom
  have hd := discArc_regular p a ha
  rw [discArc_discriminant] at hd
  obtain ⟨J₁, hJ₁, hs₁, e₁, hA₁, hS₁, i, t, hi, ht, htS, htU, hk, haux⟩ :=
    @auxiliaryArcImage.{u,u,q,z} K _ _ D hp c hm hd J hJ hs e hA hS hj
  refine ⟨hs, hcomm, e, he, hm, hA, hS, hj, hH, hP, hex, J₁, hJ₁, hs₁, e₁,
    hA₁, hS₁, i, t, hi, ht, htS, htU, hk, ?_⟩
  intro x hx
  obtain ⟨h, horb, harith, hdual⟩ := hall x hx
  exact ⟨h, horb, harith, hdual, haux x hx h hdual⟩

end Langlands.Ngo.Local
