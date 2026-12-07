import Langlands.Shimura.Unitary.SimilitudeCohomologicalHeckeRationalityReduction
import Langlands.Shimura.Unitary.HarrisAutomorphicInvariantComplements
import Langlands.Shimura.Unitary.HarrisNormalizedRationalHecke

/-! # Proof of rational Hecke structures on cohomological finite parts

This file proves `SimilitudeCohomologicalHeckeRationalityStatement` for every Harris chart. See
`SimilitudeCohomologicalHeckeRationalityProof.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- **Rational Hecke structures on cohomological finite parts** of the Harris similitude group,
for every Harris chart and every rank. -/
theorem similitudeCohomologicalHeckeRationality :
    D.SimilitudeCohomologicalHeckeRationalityStatement C := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by have := C.rank_gt_one; omega⟩
  intro hD K₀ _ _ j₀ W _ _ _ ρ₀ hirr Vinf _ _ ρinf πinf hG hGirr Vf _ _ πf hπirr hadm
    Ξ hΞ hΞK hΞL hΞG i hH U
  let : Algebra K₀ ℂ := j₀.toAlgebra
  let : Module.Finite ℚ A := D.finite_rat
  let : IsScalarTower ℚ F A := isScalarTower_rat F A
  exact D.exists_rationalHeckeEmbedding_of_automorphicLevelComparison C
    (D.positiveRealScalarStabilizer C) (D.positiveRealScalarStabilizer_commute C)
    (D.positiveRealScalarStabilizer_ad C) ρ₀ ρinf πinf πf hG hGirr hπirr hadm.1
    Ξ hΞ hΞK hΞL hΞG i hH U
    (fun χ => D.harrisAutomorphicInvariantComplements C hD U χ)
    (fun χ => D.exists_rationalLevelComparison C ρ₀ χ U hD hirr i)

end Langlands.Shimura.CentralSimpleUnitaryData
