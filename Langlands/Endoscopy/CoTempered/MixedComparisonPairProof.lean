import Langlands.Endoscopy.CoTempered.MixedComparisonPair

/-! # Proof of the inducing and the ambient comparison with a common Aubert duality -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open PacketTable PrincipalCuts MixedComparisonKeys
universe u g r i o w t v k a l uc ul n uE uX

theorem mixedInducingComparison :
    MixedInducingComparisonStatement.{g,r,i,o,t,v,k,a,n,uE,uX} := by
  intro hA hT V _ _ K B D R J y x onto hg move hdet hsq htw hp β ℓ _ Q H Kc hpsq hβ e1 e1'
    hPA hex hvpos N hvneg hsum hres hEA hE2 hv
  obtain ⟨pos, -, htwc, hcomm⟩ := hA D R J y x hg move (irrEquiv J onto hg.symm)
    (irrEquiv_heq J onto hg.symm) htw hp (fun s => irrEquiv J onto (hp s).symm) β
    (fun s => (Kc s).twisted) (fun s => irrEquiv_heq J onto (hp s).symm) hpsq hβ e1 e1' hPA
    hex (fun s f t hm => KeyChange.key hT (Kc s) f _ _
      ((atKey_heq _ rfl _).trans ((cast_heq _ _).trans (atKey_heq _ rfl t).symm)) hm)
    hvpos N hvneg hsum hres hEA hE2 hv
  exact ⟨MixedComparison.comparison hg move hdet (irrEquiv J onto hg.symm) (J.sign _) hsq
      (fun h => (htwc h).some) pos (fun s => (N s).factor) hcomm,
    rfl, irrEquiv_heq J onto hg.symm, rfl, fun _ => HEq.rfl⟩

theorem mixedAmbientComparison :
    MixedAmbientComparisonStatement.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n,uE,uX} := by
  intro hA hBF hT V _ _ K B J Λ S R W _ ok c C dual hρ hg x y p X E R₀ Jd onto hG move hdet
    hsq htw hp β ℓ _ Q H Kc hpsq hβ e1 e1' hPA hex hvpos Nn hvneg hsum hres hEA hE2 hv b hb e
    he hcl ε hε hgl σ hσ hc hσ1 ψW hψ cor hcor hF0 hF1
  obtain ⟨T, hm, hd, hn, hf⟩ := hBF hA E R₀ Jd hG move (irrEquiv Jd onto hG.symm) hdet hsq
    (irrEquiv_heq Jd onto hG.symm) htw hp (fun s => irrEquiv Jd onto (hp s).symm) β
    (fun s => (Kc s).twisted) (fun s => irrEquiv_heq Jd onto (hp s).symm) hpsq hβ e1 e1' hPA
    hex (fun s f t hm => KeyChange.key hT (Kc s) f _ _
      ((atKey_heq _ rfl _).trans ((cast_heq _ _).trans (atKey_heq _ rfl t).symm)) hm)
    hvpos Nn hvneg hsum hres hEA hE2 hv b hb e he hcl ε hε hgl σ hσ hc hσ1 ψW hψ cor hcor
    hF0 hF1
  refine ⟨T, hm, fun π => ?_, hn, hf⟩
  rw [hd]
  exact irrEquiv_heq Jd onto hG.symm π

theorem mixedComparisonPair :
    MixedComparisonPairStatement.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n,uE,uX} :=
  ⟨mixedInducingComparison, mixedAmbientComparison⟩

end Langlands.Endoscopy.CoTempered
