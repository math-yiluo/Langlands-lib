import Langlands.Endoscopy.Weighted.FacetNormalizerRealizationProof
import Langlands.Endoscopy.Weighted.FacetNormalizerMotion
import Langlands.Endoscopy.Weighted.FacetMotionAssembly

/-! # Paired realizations of parabolic cell targets from normalizer representatives -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u u' w

/-- Transfer in both directions pairs the normalizer representatives of the cells. -/
theorem pairedRealization_of_transfer
    (hT : NormalizerTransferStatement.{i,x,y,r,u,u',w})
    (hT' : NormalizerTransferStatement.{i,x,y,r,u',u,w}) :
    PairedRealizationStatement.{i,x,y,r,u,u',w} := by
  intro D I R R₀ S T q k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t₀ t v₀ v N
    hN hD h₀e h₀v₀ h₀v he hv₀ hv Y Y' Y₀ Y₀' Z Z₀ U₀ U₀' J J' U U' i i'
  refine ⟨fun c n hc => ?_, fun c n' hc => ?_⟩
  · obtain ⟨c', m, hm, hmN, l, b, hq⟩ :=
      normalizerRealization hN hD h₀e h₀v₀ h₀v he hv₀ hv J U i c n hc
    obtain ⟨m', hm', -⟩ := hT hN hD h₀e h₀v₀ h₀v he hv₀ hv U U' i i' c' m hm hmN
    exact ⟨c', m, m', hm, hm', l, b, hq⟩
  · obtain ⟨c', m', hm', hmN, l, b, hq⟩ :=
      normalizerRealization hN hD h₀e h₀v₀ h₀v he hv₀ hv J' U' i' c n' hc
    obtain ⟨m, hm, -⟩ := hT' hN hD h₀e h₀v₀ h₀v he hv₀ hv U' U i' i c' m' hm' hmN
    exact ⟨c', m, m', hm, hm', l, b, hq⟩

/-- Each cell in either field has a representative with the same target and graded
motions as a representative in the other field. -/
theorem pairedRealization : PairedRealizationStatement.{i,x,y,r,u,u',w} :=
  pairedRealization_of_transfer
    (normalizerTransfer_of_pairedMotion normalizerPairedMotion)
    (normalizerTransfer_of_pairedMotion normalizerPairedMotion)

end Langlands.Endoscopy.Weighted.Facet
