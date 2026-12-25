import Langlands.Endoscopy.CoTempered.MixedBranchFactors

/-! # Proof of `MixedBranchFactorsStatement` -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet

universe u g r i o w t v k a l uc ul n

theorem mixedBranchFactors :
    MixedBranchFactorsStatement.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} := by
  intro hAsm V _ _ K B J Λ S R W _ ok c C dual hρ hg x y p X E R₀ Jd hG move irr hdet hsqy hd
    htw hp pdual β Tw hpd hsq hβ h1 h2 hA hs hk hv Nn hvn hdec htr hEA hE2 hvy b hb e he hcl
    ε hε hεgl σ hσ hc hsplit ψW hinv cor hfull hwhole hplus
  obtain ⟨pos, hpos, htc, hcomm⟩ := hAsm J R₀ Jd y x hG move irr hd htw hp pdual β Tw hpd hsq
    hβ h1 h2 hA hs hk hv Nn hvn hdec htr hEA hE2 hvy
  let T : MixedPairing.Comparison J y x :=
    MixedComparison.comparison hG move hdet irr (Jd.sign _) hsqy (fun h => (htc h).some) pos
      (fun s => (Nn s).factor) hcomm
  have hb' : (B.P x).minus (T.move (move.symm (p.component p.flipAll))) = {b} := by
    change (B.P x).minus (move (move.symm (p.component p.flipAll))) = {b}
    rw [AddEquiv.apply_symm_apply]
    exact hb
  exact ⟨T, rfl, rfl, fun _ => HEq.rfl, ⟨
    { parity := ε
      oldParity := hε
      glParity := hεgl
      σ := σ
      hσ := hσ
      continuous := hc
      split := hsplit
      ψW := ψW
      invariant := hinv
      cor := cor
      full := hfull
      zero := PacketTable.Transfers.Negative.neg_zero (T := T) (Nn 0) rfl
      singleton := PacketTable.Transfers.Negative.neg_singleton (T := T) (Nn _) rfl
        c.X.D.factors.lift c.X.D.factors.gl b hb' e
        (by
          intro cl
          have h := he cl
          revert h
          cases c.X.D.factors.lift <;> exact id) hcl
      whole := fun Y hY => hwhole (pos 0) (hpos 0).1 (hpos 0).2.1 (hpos 0).2.2 Y hY
      plus := fun Y hY => hplus (pos _) (hpos _).1 (hpos _).2.1 (hpos _).2.2 Y hY }⟩⟩

end Langlands.Endoscopy.CoTempered
