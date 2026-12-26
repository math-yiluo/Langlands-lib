import Langlands.Ngo.Hitchin.MarkedComponentPicardRank
import Langlands.Ngo.Hitchin.NeutralNormPicardProof
import Langlands.Ngo.Hitchin.LocallyConstantSectionsProof
import Langlands.Ngo.Hitchin.GeometricPicardRankProof
import Langlands.Ngo.Hitchin.LineFrameDegreeProof

/-! # Affine rank, framed rank and degree at the same geometric parameter -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000
universe u v w d
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.Picard Langlands.AbelianScheme
open scoped Langlands.Ngo.Local

namespace Langlands.Ngo.Hitchin
attribute [local instance] finite_weylGroup

theorem markedComponentPicardRank : MarkedComponentPicardRankStatement.{u,v,w,d} := by
  intro prem proper k _ X _ _ _ I _ M N _ _ _ _ _ _ R _ β hk Θ _ _ τ α B δ E W P _ _ s hs
    Jc σ h D J₀
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro π rs F σ₀ hπ _ _ S a U Δ Z r hinv Ω _ _ z b p t Y J ev hev y q L A I' _ _ G K V
    _ _ _ _ E' C b' Q T H j hc hn hf hur hd hp
  obtain ⟨hsec, R', hR⟩ := neutralNormPicard prem proper α A E' C b' Q hc hn hd.2.1 hd.2.2.2.1
  have hconst := locallyConstantSections Y H hsec
  obtain ⟨⟨hδ,heq⟩, hrank, hiff, hmodels⟩ := geometricPicardRank prem k X β hk B E W
    P s F hs (W.deckSections_frame s hs) (W.deckSections_coord s hs) D S a σ₀ hπ
    (fun _ => W.twistedAction_chart E D) J₀ Z r hinv Ω z H j hd hp hsec hconst R' hR
  refine ⟨hδ, ?_⟩
  intro m
  have hm : m = Δ Ω b := heq
  rw [hm]
  refine ⟨rfl, hrank, hiff, ⟨R', hR, hmodels⟩, ?_⟩
  obtain ⟨hex, D₀, hbad, hsum⟩ := cameralDiscriminantSum k X β hk B E W P s F hs
    (W.deckSections_frame s hs) (W.deckSections_coord s hs) D S a σ₀ hπ
    (fun _ => W.twistedAction_chart E D) Ω b
  choose ξ hξ using hex
  obtain ⟨hnz, hsupp, hfin, c, hc', hδsum, htwice, htotal⟩ := hsum ξ hξ
  exact ⟨D₀, ξ, hfin, c, hbad, fun x => ⟨hξ x, hnz x, hc' x⟩, hsupp, hδsum, htwice,
    cameralConductorDegree E p lineFrameDegree ξ D₀ hξ hnz hsupp (Δ Ω b) c htotal⟩

end Langlands.Ngo.Hitchin
