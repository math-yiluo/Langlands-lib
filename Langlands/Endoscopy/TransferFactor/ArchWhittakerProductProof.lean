import Langlands.Endoscopy.TransferFactor.ArchDPrimeProductProof
import Langlands.Endoscopy.TransferFactor.ArchWhittakerSignProof

/-! # Whittaker-normalized product at infinity -/

noncomputable section

namespace Langlands.Endoscopy.TransferFactor.Arch.Whittaker

universe u

/-- The common Whittaker scalar contributes the determinant at the image of `-1`
to the product of the two corrected normalizations (Kottwitz–Shelstad, §5.5). -/
theorem normalizedProduct : NormalizedProductStatement.{u} := by
  intro F K _ _ _ _ _ ψ W _ _ L D D' q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH v
    h ΔD Δ' hD h' γH γG c c' hreg hc hinv hc'
  let _ : Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ)) := by
    cases ψ with
    | real e => exact ⟨Or.inl ⟨e⟩⟩
    | complex e => exact ⟨Or.inr ⟨e⟩⟩
  have hsq := (epsilonSign F K ψ G H dG dH).1
  have hbase := Weil.deltaZeroDPrimeProduct F K W L.untwisted _ D D' q G H a₀ dsc dG dH ℓ pair
    art jH s₀ sH v h'.1 h γH γG c c' hreg hc hinv hc'
  rw [hD γH γG c hreg hc hinv, h'.2 γH γG c' hreg hc', mul_mul_mul_comm, ← pow_two,
    hbase, hsq]

end Langlands.Endoscopy.TransferFactor.Arch.Whittaker
