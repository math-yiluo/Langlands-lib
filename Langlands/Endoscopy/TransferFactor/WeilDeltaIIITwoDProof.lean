import Langlands.Endoscopy.TransferFactor.WeilNormalizationStatements
import Langlands.Endoscopy.TransferFactor.WeilRelativeIndependence
import Langlands.Endoscopy.TransferFactor.QuasiSplitPartNonzero

/-! # Inversion of the χ-data in the D normalization -/

noncomputable section

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

private theorem deltaII_inv {F K X : Type u} [Field F] [Field K] [Algebra F K] [AddCommGroup X]
    (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R RH : Finset X) (a : X → Kˣ)
    (χ : X → Kˣ → ℂˣ) (t : Multiplicative X →* Kˣ) :
    deltaII ρ R RH a (fun α x => (χ α x)⁻¹) t = (deltaII ρ R RH a χ t)⁻¹ := by
  classical
  unfold deltaII
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun O _ => ?_
  unfold chiValue
  split <;> simp

private theorem cancel_common (i b j k k' d : ℂ)
    (hi : i ≠ 0) (hj : j ≠ 0) (hk' : k' ≠ 0) (hn : i * b * k * d ≠ 0)
    (he : i * b * j * k * d = i * b⁻¹ * j * k' * d) :
    b * k'⁻¹ * (b * k) = 1 := by
  obtain ⟨hn', hd⟩ := mul_ne_zero_iff.mp hn
  have hb := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn').1).2
  have h : b * k = b⁻¹ * k' := by
    apply mul_left_cancel₀ (mul_ne_zero hi hj)
    calc
      i * j * (b * k) = i * b * j * k := by ring
      _ = i * b⁻¹ * j * k' := mul_right_cancel₀ hd he
      _ = i * j * (b⁻¹ * k') := by ring
  rw [h, mul_mul_mul_comm, mul_inv_cancel₀ hb, inv_mul_cancel₀ hk', one_mul]

/-- In standard endoscopy, the term of Kottwitz–Shelstad (5.1.2) satisfies
`(Δ_II Δ_III₂,D) (Δ_II Δ_III₂) = 1` whenever both choices of χ-data are admissible
at a strongly regular point. -/
theorem deltaIIITwoDComparison : DeltaIIITwoDComparisonStatement.{u} := by
  classical
  intro F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art
    jH s₀ sH hd γH γG c hreg hc hc'
  -- Both input theorems allow any absolute value, and the Δ_IV terms cancel.
  let v : AbsoluteValue F ℝ := AbsoluteValue.trivial
  have hn := deltaQuasiSplitPart_ne_zero D q a₀ dsc dG dH ℓ pair art jH s₀ sH v hd hreg hc
  have he := deltaZeroIndependence F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH v
    hd γH γG c c.invChi hreg hc hc'
  let i := choiceDeltaI a₀ dsc c
  let b := choiceDeltaII c
  let j := choiceDeltaIIIOne a₀ γG c
  let k := choiceDeltaIIITwo D q pair s₀ sH c
  let k' := choiceDeltaIIITwo D q pair s₀ sH c.invChi
  let d := choiceDeltaIV v c
  have hinv : choiceDeltaII c.invChi = b⁻¹ := deltaII_inv _ _ _ _ c.chi _
  change i * b * j * k * d = i * choiceDeltaII c.invChi * j * k' * d at he
  rw [hinv] at he
  have hk : (deltaIIITwoD D q pair s₀ sH c : ℂ) = k'⁻¹ := Units.val_inv_eq_inv_val _
  rw [hk]
  exact cancel_common i b j k k' d (Units.ne_zero _) (Units.ne_zero _) (Units.ne_zero _) hn he

end Langlands.Endoscopy.TransferFactor.Weil
