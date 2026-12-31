import Langlands.Stabilization.Descent.DescentEvaluated

/-! # Combining the transfer and mass evaluations -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy.SimultaneousTransfer Global GeometricCoefficients Filter TwistedElliptic
open DescentFibre DescentCharacterFibre DescentParameters DescentDiagram DescentPresented
open DescentUniform
open scoped Classical RestrictedProduct

set_option maxHeartbeats 1600000 in
theorem descentEvaluated : DescentEvaluatedStatement := by
  intro hred hev hgerm hrows hlim hinv hspec hpres hann hem hroots hratio hadj hgauge hweyl
    hprim horbit hobs hcount hprod hquot hvol hmeasure hc hinter hind hmass
    F _ _ V hV B D _ U _ _ Y G _ K ω b s m C a hdata
  obtain ⟨hI, X, R, _, A, H, _, _, _, P, S, _, π, s₀, M, σ, E, p, e, hp, ht, hf, ⟨ep⟩, hin,
    ⟨hw, htr⟩, Γ, _, _, L, _, _, _, T, _, _, Q₁, Q₂, _, _, _, _, q₁, q₂, q₃, dual, Z, target, q,
    hpair, hbounds, hrat, hcomp, hrec, hinput⟩ := hdata
  -- Use the same three images for rational recovery and the mass calculation.
  obtain ⟨_, hindex, _, hcard, hfin, hcrit⟩ := hobs hann hem hroots hratio hadj hgauge hweyl hprim
    horbit E p hp ht hf (D := L) T Q₁ Q₂ q₁ q₂ q₃ dual hpair hbounds
  have hP := Nat.card_congr ep.toEquiv
  obtain ⟨hr, ha, hne⟩ := hmass hcount hprod hquot hvol hmeasure hc hinter hind V hV
    q₁ q₂ q₃ hindex Y m C a (hP.trans hcard) hinput
  obtain ⟨htest, hvan, hcalc⟩ := (hpres hred hev hgerm hrows hlim hinv hspec E p hp ht hf).2
    D Y.Y Y.ω Y.ωH Y.N Y.H U Y.L hin
  let := Fintype.ofFinite (Classes M)
  let δ : Classes M → ℂˣ := fun j => Y.δ (e j)
  have hsum : ∑ j, (δ j : ℂ) = ∑ j, (Y.δ j : ℂ) := Fintype.sum_equiv e _ _ fun _ => rfl
  have hz (hD : IsEmpty D) : ∑ j, (δ j : ℂ) = 0 := by
    by_contra hn
    obtain ⟨d⟩ := hrat ((hcrit target q δ hcomp hrec).2.1 hn)
    exact hD.false d
  refine ⟨?_, hr, ha, ?_, fun d => (hne d).1, fun hD => hsum.symm.trans (hz hD), ?_⟩
  · unfold Row.First Row.transfer
    rw [← hsum, hP]
    rcases isEmpty_or_nonempty D with hD | hD
    · exact Eventually.of_forall fun W => by simp [hz hD, descentAverage]
    rcases isEmpty_or_nonempty (Classes M) with hj | hj
    · exact Eventually.of_forall fun W => by rw [hvan hj W]; simp
    -- Only this branch needs matching tests and the local comparisons.
    obtain ⟨B₀, N, T₀, f₀, δ', hm, hd, hf₀, hlocal⟩ := htr hj hD
    rw [hf₀]
    apply hcalc N T₀ f₀ hm hd K ω b s δ δ' hz
    intro _
    filter_upwards [hw, hlocal] with W h₁ h₂
    intro d u
    exact ⟨(h₁ d u).1, (h₁ d u).2, h₂ d u⟩
  · filter_upwards [hw] with W h
    intro d u
    rw [Row.weight, (h d u).1, (h d u).2, map_mul]
  · intro W hn
    obtain ⟨hχ, hj⟩ := htest W hn
    exact ⟨hχ, hj.map e⟩

end Langlands.Stabilization.Descent
