import Langlands.Ngo.Local.TwistedEndoscopicPicard
import Langlands.Ngo.CameralRootOpenProof
import Langlands.Ngo.Local.EndoscopicPicardProof

/-! # Endoscopic transfer on the residue Picard functor -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v w z t

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local
open Cameral Cameral.FixedChart

attribute [local instance] HasTransfer.affinePull HasTransfer.smoothPull

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem twistedEndoscopicPicard : TwistedEndoscopicPicardStatement.{u,v,w,z,t} := by
  intro k K L _ _ _ _ _ _ _ _ _ _ I J _ _ X Y _ _ _ _ _ _ G H _ _ _ h bG bH hg hh
    S f D E C _ _ _ ρ σ Q a b θ φ A B δ η' ν l M N _ _ _ _ _ _ e e' he he' w x hx ha T hs
  refine ⟨Q.nonempty_discFrame _, ?_⟩
  intro s
  let c := extendParameter (Y := B.base.bundle) L x
  have hr := discCoefficientExtensionMap_over L hx
  let d := discParam (η'.map.app _ s) c hr
  have hext := generic_extension L (x ≫ ν.left) (V := A.regular) (by
    rw [← Category.assoc]
    exact ha)
  have hd := transferArc_regular s c hr l (by
    change (Spec.algebraMap (PowerSeries L) (LaurentSeries L) ≫
      (discCoefficientExtensionMap K L ≫ x) ≫ ν.left) ⁻¹ᵁ A.regular = ⊤
    rw [Category.assoc]
    exact hext)
  have hres : extendArc d (endoscopicResultant h (invariants_le L h) hs) =
      discResultant s c hr h η' hs := extendArc_resultant s c hr hs
  change discResultant s c hr h η' hs ≠ 0 ∧
    HasResidueKernel k (w.atParameter x) (discResultant s c hr h η' hs).order.toNat
  rw [← hres]
  refine ⟨(transferArc_nonzero h _ _ hs hd).2, ?_⟩
  have hgL := goodCharacteristic_extension (K := L) hg
  have hhL := goodCharacteristic_extension (K := L) hh
  obtain ⟨P⟩ := cameralRootOpen L I X Y G bG hgL (fixedModel hgL)
  obtain ⟨R⟩ := cameralRootOpen L J X Y H bH hhL (fixedModel hhL)
  have := P.affine
  have := R.affine
  have := P.smooth
  have := R.smooth
  let u := HasTransfer.splitDiscExtension s c w he he' d (discParam_spec _ _ _)
    hg hh P.pointsIso R.pointsIso x rfl
  obtain ⟨aG, aH, _, _, ⟨hn, _⟩, hcol⟩ := endoscopicPicard L I J X Y G H h bG bH
    hgL hhL T hs (extendArc d) hd P.group R.group P.pointsIso R.pointsIso
  have := isAffineHom_of_isAffine
    (arcGroup (transferArc (invariants_le L h) (extendArc d)) P.group).toGrp.X.hom
  have := isAffineHom_of_isAffine (arcGroup (extendArc d) R.group).toGrp.X.hom
  exact hasResidueKernel_of_extension k u hn hcol

end Langlands.Ngo.Local
