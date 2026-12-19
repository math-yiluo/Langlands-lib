import Langlands.Ngo.Local.EndoscopicPicard
import Langlands.Ngo.Local.CameralPicardProof
import Langlands.Ngo.CameralTransferRegularProof
import Langlands.GroupScheme.Loop.LocalRepresentativeProof

/-! # Local endoscopic transfer from the cameral Picard comparison -/

noncomputable section

universe u v w z

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.IntegralModel

namespace Langlands.Ngo.Local

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem endoscopicPicard : EndoscopicPicardStatement.{u,v,w,z} := by
  have pG := cameralPicard.{u,v,z}
  have pH := cameralPicard.{u,w,z}
  intro K _ _ I J _ _ X Y _ _ _ _ _ _ G H _ _ _ h b c hb hc S hs a ha M N _ _ _ _ e f
  let i := Cameral.invariants_le K h
  let t := transferArc i a
  let A := arcGroup t M
  let B := arcGroup a N
  have ha' := (transferArc_nonzero h i a hs ha).1
  obtain ⟨mG, aG, sG, _, _, _, ⟨V, _⟩, hV, _, _, dG⟩ := pG.of_root K I X Y G b hb t ha M e
  obtain ⟨mH, aH, sH, hj, hN, _, ⟨Q, _⟩, hQ, hU, ⟨x, hx⟩, dH⟩ :=
    pH.of_root K J X Y H c hc a ha' N f
  refine ⟨aG, aH, sG, sH, ?_⟩
  have : IsAffineHom A.toGrp.X.hom := isAffineHom_of_isAffine _
  have : IsAffineHom B.toGrp.X.hom := isAffineHom_of_isAffine _
  have hd : lieDefectDimension t = lieDefectDimension a + resultantOrder h i a hs := by
    obtain ⟨hg, _, eg, _⟩ := dG x (hx.transfer i a)
    obtain ⟨hh, _, eh, _⟩ := dH x hx
    rw [cameralConductor_transfer h x hg hh, discriminantOrder_transfer h i a hs ha] at eg
    omega
  obtain ⟨hg, Z, aZ, sZ, d, _, _, _, _, _, n, v, _, _, hv⟩ := hN
  have : IsAffineHom Z.toGrp.X.hom := isAffineHom_of_isAffine _
  obtain ⟨⟨U, ht⟩, _⟩ := hU Z d
  have hu : U.dim = 0 := (hv U ht).1
  let j := arcRootComparison a f
  let g := AffinePointComparison.map
    (normalizedComparison (LaurentSeries K) (cameralAction a) (characterAction H) j d)
  have he : IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map g) :=
    AffinePointComparison.isIso_baseChange_map (LaurentSeries K) _
      (isIso_normalizedComparison (LaurentSeries K) _ _ j d hg hj)
  have hv' := hV V
  rw [hd] at hv'
  have hf := isIso_endoscopicTransfer h a e f cameralTransferRegular hb hc ha
  exact ⟨hasPicardSequence_of_dim (endoscopicTransfer h a e f) localRepresentative picardKernel
      g hf he V Q U ht hu.le
    (lieDefectDimension a) (resultantOrder h i a hs) hv' (hQ Q),
    lieColength_of_dim picardKernel (endoscopicTransfer h a e f) g hf he V Q U ht hu.le
      (lieDefectDimension a) (resultantOrder h i a hs) hv' (hQ Q)⟩

end Langlands.Ngo.Local
