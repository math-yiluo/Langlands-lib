import Langlands.Stabilization.Local.WeightedPadic.SimultaneousFaces
import Langlands.Stabilization.Local.WeightedPadic.FaceCompressionProof
import Langlands.Stabilization.Local.WeightedPadic.FaceGalleryProof
import Langlands.Stabilization.Local.WeightedPadic.AdjacentTransportProof
import Langlands.Stabilization.Local.WeightedPadic.ChangeParabolicReductionProof

/-! # A common open locus for relative weights at all Levi spaces -/

noncomputable section
set_option autoImplicit false
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis
open TraceFormula.Ordinary.WeightedCharacter Hecke.TestFunction
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w r

set_option maxHeartbeats 1800000 in
/-- Extract all the face traces from a single compression in the original base. -/
theorem simultaneousFaces : SimultaneousFacesStatement.{u,v,w,r} := by
  intro hB hv F _ _ _ _ _ X M N L Q E _ _ Λ D _ _ Γ e d B _ _ _ R b C G hΓ hX hN f
  have hA := (hv G.P hX).2.1 hN
  have hY (Z) := (hv (G.piece Z).inner (G.piece Z).unitary).2.1 hN
  have change : ChangeParabolicStatement.{u,w,r} :=
    changeParabolicReduction hB hv adjacentTransport
  let K₀ : OpenSubgroup (rationalPoints X.G) := ⟨G.A.baseChart.L.chart.K, G.A.A.openCompact⟩
  obtain ⟨N₀, hn, -, hf⟩ := commonCompactOpenBiInvariance _ {f} K₀
  choose J hJ using fun Z => faceCompression.{u,w,r} (G.piece Z) f
  refine ⟨N₀ ⊓ Finset.univ.inf J, ?_⟩
  intro K hK H τ
  have hk : K ≤ N₀ := hK.trans inf_le_left
  have hk' : K.toSubgroup ≤ N₀.toSubgroup := hk
  obtain ⟨S, ho, hd, hs⟩ := faceGallery hB adjacentTransport change G.A hΓ hA τ K f (hk.trans hn)
    (biInvariant_antitone hk' hk' (hf f (Finset.mem_singleton_self f)))
  have face (Z : ↥(leviSpaces R G.a)) : ∃ W : Set (RealTorus Γ), IsOpen W ∧ Dense W ∧
      ∀ ν ∈ W, ∀ {P' : SourceLevi X N} (C' : RationalChambers P' d R G.a),
        C'.A.base.val = (G.piece Z).S ∪ (G.piece Z).system.A.base.val →
        C'.A.parabolic = G.A.A.parabolic → C'.realize = G.A.realize →
        ∀ A' : C'.Compression τ ν f, A'.level = K → ν ∈ A'.S →
        faceWeight R G.a A'.raw (G.piece Z).S = H.value τ Z ν := by
    have hkj : K ≤ J Z := (hK.trans inf_le_right).trans (Finset.inf_le (Finset.mem_univ Z))
    obtain ⟨J', hj⟩ := hJ Z K
    let L₀ : OpenSubgroup (rationalPoints (G.piece Z).Y.G) :=
      ⟨(G.piece Z).system.baseChart.L.chart.K, (G.piece Z).system.A.openCompact⟩
    obtain ⟨N', hn', -, hg⟩ := commonCompactOpenBiInvariance _ {H.test Z} (J' ⊓ L₀)
    have hnK : N' ≤ L₀ := hn'.trans inf_le_right
    obtain ⟨W, hw, hdw, hw'⟩ := faceGallery hB adjacentTransport change (G.piece Z).system hΓ (hY Z) τ N' (H.test Z) hnK
      (hg _ (Finset.mem_singleton_self _))
    refine ⟨W, hw, hdw, ?_⟩
    intro ν hν P' C' hb hp he A' hA' hs'
    obtain ⟨T, ht, ht', -⟩ := hw' ν hν
    have hlev : T.level ≤ J' := ht.trans_le (hn'.trans inf_le_left)
    exact (hj hkj hΓ hA (hY Z) C' hb hp he (H.constant Z) A' T hA' hlev hs' ht').2.trans
      (T.value_eq (H.weighted Z))
  choose W hw hdw hw' using face
  have : CompactSpace (RealTorus Γ) := hΓ.compact
  have : T2Space (RealTorus Γ) := (spectralMeasure Γ hΓ).2.1
  have ow := isOpen_iInter_of_finite hw
  refine ⟨S ∩ ⋂ Z, W Z, ho.inter ow, hd.inter_of_isOpen_right (dense_iInter_of_isOpen hw hdw) ow, ?_⟩
  intro ν hν
  obtain ⟨A, hl, ht, hall⟩ := hs ν hν.1
  refine ⟨A, hl, ht, fun Z => ?_⟩
  obtain ⟨U, hu, -⟩ := (G.piece Z).chambers (G.piece Z).system.A.base
  obtain ⟨P', C', hb, hp, he, A', hl', ht', htransport⟩ := hall U
  exact (htransport _ (G.piece Z).face).trans (hw' Z ν (Set.mem_iInter.mp hν.2 Z) C'
    ((congrArg Subtype.val hb).trans hu) hp he A' hl' ht')

end Langlands.Stabilization.Local.WeightedPadic
