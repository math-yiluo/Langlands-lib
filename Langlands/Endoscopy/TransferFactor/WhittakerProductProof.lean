import Langlands.Endoscopy.TransferFactor.WhittakerProduct
import Langlands.Endoscopy.TransferFactor.WhittakerSignProof
import Langlands.Endoscopy.TransferFactor.WeilDPrimeProductProof

/-! # Comparison of the two normalized factors -/

noncomputable section

namespace Langlands.Endoscopy.TransferFactor.Whittaker

universe u

/-- The common local constant contributes its square to the product. -/
theorem normalizedProductOfUnnormalized
    (hprod : Weil.DeltaZeroDPrimeProductStatement.{u}) : NormalizedProductStatement.{u} := by
  intro p hp B e ε hε E ψ μ F W K _ _ _ L D D' q G H _ _ _ _ a₀ _ _
    dsc dG dH ℓ pair art jH s₀ sH v h ΔD Δ' η hD h' γH γG c c' hreg hc hinv hc'
  let _ := (LocalFactor.CommonClosure.fieldData B E).topology
  let _ := (LocalFactor.CommonClosure.fieldData B E).valuativeRel
  let _ := (LocalFactor.CommonClosure.fieldData B E).localField
  have hsq := (epsilonSign p B e ε hε E ψ μ K q h.continuous G H dG dH).1
  have hbase := hprod F K W L.untwisted _ D D' q G H a₀ dsc dG dH ℓ pair art jH s₀ sH
    v h'.1 h γH γG c c' hreg hc hinv hc'
  rw [hD γH γG c hreg hc hinv, h'.2 γH γG c' hreg hc', mul_mul_mul_comm, ← pow_two,
    hbase, ← hsq, Units.val_pow_eq_pow_val]

/-- KS §5.5 for ordinary endoscopy with the local constant of the splitting tori. -/
theorem normalizedProduct : NormalizedProductStatement.{u} :=
  normalizedProductOfUnnormalized Weil.deltaZeroDPrimeProduct

end Langlands.Endoscopy.TransferFactor.Whittaker
