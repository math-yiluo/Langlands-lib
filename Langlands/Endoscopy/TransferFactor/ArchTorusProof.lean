import Langlands.Endoscopy.TransferFactor.ArchTorus
import Langlands.Endoscopy.TransferFactor.TorusProof

/-! # The archimedean transfer character of a torus -/

noncomputable section
universe u v
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.LocalDuality

namespace Langlands.Endoscopy.TransferFactor.Arch

set_option maxHeartbeats 1000000 in
/-- The ordinary five factors and their ratio for a real or complex torus. -/
theorem torusTransfer : TorusTransferStatement.{u,v} := by
  intro F K _ _ _ _ _ _ G _ a hG W _ _ L z D q j s₀ sH P b x ρX ρY h₀ hH hs₀ hsH
  obtain ⟨-, hrestrict, c, hc, hu, hz, factors⟩ :=
    TransferFactor.torusTransfer F K G a hG D q j s₀ sH h₀ hH hs₀ hsH
  refine ⟨c, hc, hu, hz, ?_⟩
  intro pair hp _ _ d sT vF aData χ χW dI dII dIII₁ dIII₂ dIV Δ
  have hsign {κ : fixedDual (torusAction F K a.scTorus)}
      (hk : κ.val = scRestriction F K a sT) {y : TorusH1 F K a.scTorus} {w : ℂˣ}
      (hw : HasSignValue F K a.scTorus κ y w) : w = 1 := by
    obtain ⟨_, _, -, he, -⟩ := hw
    rw [← he, hk, hrestrict, MonoidHom.one_apply]
  have hI : dI = 1 := by
    unfold dI deltaI
    split
    · rename_i h
      obtain ⟨_, _, _, _, _, _, _, hk, hv⟩ := h.choose_spec
      exact hsign hk hv
    · rfl
  have hIII₁ (t) : dIII₁ t = 1 := by
    unfold dIII₁ deltaIIIOne
    split
    · rename_i h
      obtain ⟨_, _, _, hk, hv⟩ := h.choose_spec
      exact inv_eq_one.mp (hsign hk hv)
    · rfl
  have product (t) : dII t = 1 ∧ dIII₁ t = 1 ∧ dIII₂ t = pair c t ∧ dIV t = 1 ∧
      Δ t = (pair c t : ℂ) := by
    obtain ⟨hII, hIV, -, hIII₂, -, -⟩ := factors pair hp t vF aData χ χW
    have hv : dIV t = 1 := by
      unfold dIV
      rw [hIV, one_pow]
    have h₂ : dII t = 1 := hII
    have h₃ : dIII₂ t = pair c t := hIII₂
    refine ⟨h₂, hIII₁ t, h₃, hv, ?_⟩
    unfold Δ
    rw [hI, h₂, hIII₁, h₃, hv]
    simp
  refine ⟨hI, product, fun t t' => ?_⟩
  obtain ⟨-, -, -, -, ht⟩ := product t
  obtain ⟨-, -, -, -, ht'⟩ := product t'
  rw [ht, ht', map_div, Units.val_div_eq_div_val]

end Langlands.Endoscopy.TransferFactor.Arch
