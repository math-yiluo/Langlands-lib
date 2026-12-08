import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexInversionFlagMinors
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexTemperedLeviDescent
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealTemperedClosedConeHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedEqualInversions
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedInducedNontrivial

/-!
# Strict-cone nonvanishing for archimedean tempered blocks

Complex flag multipliers shift the integral to absolute convergence. The resulting
nonvanishing and its real counterpart reduce the full tempered statement to the
normalized cocycle and the complex principal-series Banach extension.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric

variable {N : ℕ} {B : BlockShape N} {σ : Equiv.Perm (Fin B.length)}

/-- In the complex compact picture, integral shifts realized by flag polynomials can
increase all inversion gaps past any fixed real bound. -/
theorem exists_complex_inversionWeightMultipliers (s : Fin B.length → ℂ) (c : ℝ) :
    ∃ d : Fin B.length → ℂ, HasInversionWeightMultipliers (F := ℂ) B σ d ∧
      ∀ ij ∈ permutationInversions B.length σ,
        0 ≤ (d ij.1 - d ij.2).re ∧ c < ((s + d) ij.1 - (s + d) ij.2).re := by
  let bound := ∑ i, |(s i).re|
  obtain ⟨ℓ, hℓ⟩ := exists_nat_gt (max c 0 + 2 * bound)
  let d (i : Fin B.length) : ℂ := -((ℓ : ℂ) * (i.val : ℂ))
  refine ⟨d, ComplexInversionFlags.hasInversionWeightMultipliers_neg_mul_index B σ ℓ, ?_⟩
  intro ij hij
  have hlt : ij.1 < ij.2 := ((mem_permutationInversions_iff B.length σ ij).mp hij).1
  have hindex : (ij.1.val : ℝ) + 1 ≤ ij.2.val := by
    exact_mod_cast (Nat.succ_le_of_lt (show ij.1.val < ij.2.val from hlt))
  have hgap : (d ij.1 - d ij.2).re = (ℓ : ℝ) * ((ij.2.val : ℝ) - ij.1.val) := by
    simp [d, Complex.mul_re]
    ring
  have hℓ₀ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hshift : (ℓ : ℝ) ≤ (d ij.1 - d ij.2).re := by
    rw [hgap]
    calc
      (ℓ : ℝ) = (ℓ : ℝ) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hℓ₀
  have hab (i : Fin B.length) : |(s i).re| ≤ bound :=
    Finset.single_le_sum (fun j _ => abs_nonneg (s j).re) (Finset.mem_univ i)
  have hs : -2 * bound ≤ (s ij.1 - s ij.2).re := by
    rw [Complex.sub_re]
    linarith [neg_le_abs (s ij.1).re, le_abs_self (s ij.2).re, hab ij.1, hab ij.2]
  refine ⟨hℓ₀.trans hshift, ?_⟩
  have hadd :
      ((s + d) ij.1 - (s + d) ij.2).re = (s ij.1 - s ij.2).re + (d ij.1 - d ij.2).re := by
    simp only [Pi.add_apply, Complex.sub_re, Complex.add_re]
    ring
  rw [hadd]
  linarith [le_max_left c 0]

/-- A regular normalized value for complex tempered blocks is nonzero wherever the
scalar normalizing denominator is nonzero for the inducing Langlands parameters. -/
theorem complexTemperedValue_ne_zero_of_normalizingDenominator_ne_zero
    {π : Blocks ℂ B} (a : ℂˣ)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock complexParameterSystem (π i))
    {s : Fin B.length → ℂ}
    (hden : ∀ ds, IsBlockParameters complexParameterSystem π ds →
      normalizingDenominator complexParameterSystem σ ds a s ≠ 0)
    {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsNormalizedValue complexParameterSystem a σ π s A) : A ≠ 0 := by
  refine normalizedValue_ne_zero_of_inversionWeightMultipliers (LeviTensor.complexCompactFactor N)
    (complexPairEpsilon_differentiable a) hden
    (exists_complex_inversionWeightMultipliers s) (fun t => ?_) hA
  let _ := complex_temperedInducedNontrivial π hπ t
  exact exists_ne 0

/-- Every regular normalized value for complex tempered blocks is nonzero on the strict cone. -/
theorem complexTemperedStrictNonvanishing : TemperedStrictNonvanishing complexParameterSystem := by
  intro a N B π hπ σ s hs A hA
  refine complexTemperedValue_ne_zero_of_normalizingDenominator_ne_zero a hπ
    (fun ds hds => ?_) hA
  have ht := complexBlockParameters_tempered (fun i => (hπ i).1) (fun i => (hπ i).2) hds
  exact (complexNormalizingFactors_ne_zero_of_tempered σ ds s ht.2).2 hs a

/-- The strict-cone nonvanishing assertion for both archimedean fields. -/
def ArchimedeanTemperedStrictNonvanishing : Prop :=
  TemperedStrictNonvanishing realParameterSystem ∧ TemperedStrictNonvanishing complexParameterSystem

theorem archimedeanTemperedStrictNonvanishing : ArchimedeanTemperedStrictNonvanishing :=
  ⟨realTemperedStrictNonvanishing, complexTemperedStrictNonvanishing⟩

/-- The normalized cocycle and the complex principal-series Banach extension imply the
full archimedean tempered holomorphy and nonvanishing statement. -/
theorem temperedHolomorphyStatement_of_cocycle_of_banachExtension
    (hcoc : NormalizedCocycleStatement) (hext : ComplexPrincipalSeriesBanachExtensionStatement.{0}) :
    TemperedHolomorphyStatement := by
  have hreal := realTemperedClosedConeHolomorphy
  have hcomplex := complexTemperedClosedConeHolomorphy_of_banachExtension hext
  exact ⟨temperedHolomorphyFor_of_strict_and_equal hcoc.1 hreal realTemperedStrictNonvanishing
      (temperedInjectivityOnEqualInversions_of_cocycle hcoc.1 hreal),
    temperedHolomorphyFor_of_strict_and_equal hcoc.2 hcomplex complexTemperedStrictNonvanishing
      (temperedInjectivityOnEqualInversions_of_cocycle hcoc.2 hcomplex)⟩

end Langlands.NormalizedIntertwining.Archimedean
