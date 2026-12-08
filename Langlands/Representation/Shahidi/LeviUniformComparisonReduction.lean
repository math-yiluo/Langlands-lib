import Langlands.Representation.Shahidi.EqualRankGeometricNormalization
import Langlands.Representation.Shahidi.LeviPinnedLocalCoefficientStatements

/-! # Reduction to rectangular measures

The geometric equal-rank measures can realize the rectangular measures in the
first clause of the uniform comparison. This identifies the remaining comparison
with that clause. -/

noncomputable section

namespace Langlands.Shahidi

open HarmonicAnalysis RankinSelberg

universe uF uV

/-- The rectangular-measure clause of the uniform comparison, with the
intertwining and Jacquet measures chosen before the representations. -/
def LeviRectangularLocalCoefficientGammaStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ),
    F.canonicalTopologicalData.additiveConductor ψ = 0 →
    ∀ (m n : ℕ),
      letI := F.canonicalTopologicalData.topology
      letI := borel F.Carrier
      ∃ νI νJ : AdditiveHaarMeasure F.Carrier,
        ∀ {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
          [Module ℂ V₂]
          (π₁ : Representation ℂ (Langlands.GeneralLinear (m + 1) F.Carrier) V₁)
          (π₂ : Representation ℂ (Langlands.GeneralLinear (n + 1) F.Carrier) V₂),
          Whittaker.IsGeneric ψ m π₁ → Whittaker.IsGeneric ψ n π₂ →
          ∀ ω : F.Carrierˣ →* ℂˣ, Classification.HasGLCentralCharacter F.Carrier (n + 1) π₂ ω →
          IsLeviLocalCoefficientGammaComparison F ψ ν π₁ π₂ ω
            (rectangularMeasure νI (n + 1) (m + 1)) (rectangularMeasure νJ (n + 1) (m + 1))
            (rectangularMeasure νJ (m + 1) (n + 1))

/-- The two formulations are equivalent because the chosen measures at equal ranks
can be supplied by a geometrically normalized datum. -/
theorem leviUniformLocalCoefficientGamma_iff_rectangular :
    LeviUniformLocalCoefficientGammaStatement.{uF, uV} ↔
      LeviRectangularLocalCoefficientGammaStatement.{uF, uV} := by
  constructor
  · intro h p _ F ψ ν hψ
    exact (h p F ψ ν hψ).1
  · intro h p _ F ψ ν hψ
    have hRect := h p F ψ ν hψ
    refine ⟨hRect, ?_⟩
    intro n hn
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨νI, νJ, hPair⟩ := hRect (r + 1) (r + 1)
    obtain ⟨d, hGeo, hI, hJ, hJ'⟩ := exists_equalRankGeometricNormalized F ψ ν.val ν.property νI νJ r
    refine ⟨d, hGeo, ?_⟩
    intro V₁ V₂ _ _ _ _ π₁ π₂ h₁ h₂ ω hω
    rw [hI, hJ, hJ']
    exact hPair π₁ π₂ h₁ h₂ ω hω

end Langlands.Shahidi
