import Langlands.Endoscopy.TransferFactor.ArchDeltaIIITwoDProof
import Langlands.Endoscopy.TransferFactor.ArchInverseDatumProof

/-! # The unnormalized product at an infinite place -/

noncomputable section

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

private theorem product (i b j kD k d : ℂ) (hi : i ≠ 0) (hj : j ≠ 0)
    (hk : b * kD * (b * k) = 1) :
    i * b * j * kD * d * (i⁻¹ * b * j⁻¹ * k * d) = d ^ 2 := by
  calc
    _ = (i * i⁻¹) * (j * j⁻¹) * (b * kD * (b * k)) * d ^ 2 := by ring
    _ = _ := by rw [mul_inv_cancel₀ hi, mul_inv_cancel₀ hj, hk, one_mul, one_mul, one_mul]

/-- In the product only the two discriminant factors survive. -/
theorem deltaZeroDPrimeProduct : DeltaZeroDPrimeProductStatement.{u} := by
  intro F K _ _ _ _ _ _ W _ _ L aL D D' q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art
    jH s₀ sH v hD hd γH γG c c' hreg hc hinv hc'
  have hk := deltaIIITwoDComparison F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH
    hd γH γG c hreg hc hinv
  rw [deltaZeroInverseDatum F K W L aL D D' q G H a₀ dsc dG dH ℓ pair art jH s₀ sH v
    hD hd γH γG c c' hreg hc hc']
  exact product (choiceDeltaI a₀ dsc c) _ (choiceDeltaIIIOne a₀ γG c) _ _ (choiceDeltaIV v c)
    (Units.ne_zero _) (Units.ne_zero _) hk

end Langlands.Endoscopy.TransferFactor.Arch.Weil
