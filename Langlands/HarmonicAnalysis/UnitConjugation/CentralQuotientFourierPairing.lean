import Langlands.HarmonicAnalysis.UnitConjugation.CentralQuotientConjugation
import Langlands.HarmonicAnalysis.UnitConjugation.PairingFourier

/-! # Transposition of the Fourier pairing along central quotient conjugation -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory

universe u v

/-- Transposing the Fourier kernel through a central quotient conjugation
inverts the conjugating class. -/
def CentralQuotientFourierPairingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A],
    haveI := IsModuleTopology.isTopologicalRing F A
    ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
      (μ : AdditiveHaarMeasure A) (q : Aˣ ⧸ Subgroup.center Aˣ) (f g : SchwartzBruhat A),
      (∫ Y, f Y * pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g
        (centralQuotientConjugation F q Y) ∂μ.measure) =
      ∫ W, g W * pairingFourierSB ψ hB.isSymm hB.nondegenerate μ f
        (centralQuotientConjugation F q⁻¹ W) ∂μ.measure

theorem centralQuotientFourierPairing : CentralQuotientFourierPairingStatement.{u, v} := by
  intro F _ _ _ _ A _ _ _ _ _ _ _
  have := IsModuleTopology.isTopologicalRing F A
  intro ψ B hB μ q f g
  have : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  have : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  let γ := centralQuotientConjugation F (A := A)
  have hPair (Y W : A) : B (γ q Y) W = B (γ q⁻¹ W) Y := by
    induction q using QuotientGroup.induction_on with
    | H u =>
      let E := conjugationHomeomorph u
      have h := hB.conj_invariant u Y (E.symm W)
      change B (E Y) (E (E.symm W)) = B Y (E.symm W) at h
      rw [E.apply_symm_apply] at h
      exact h.trans (hB.isSymm.eq Y (E.symm W))
  let k (p : A × A) : ℂ := pairingCharacter ψ B (γ q p.1) p.2 * f p.1 * g p.2
  have hc : Continuous (fun p : A × A => γ q p.1) :=
    (continuous_centralQuotientConjugation F).comp (continuous_const.prodMk continuous_fst)
  have hχ : Continuous (fun p : A × A => pairingCharacter ψ B (γ q p.1) p.2) :=
    (ψ.continuous_complex.comp (IsModuleTopology.continuous_bilinear_of_finite_left B)).comp
      (hc.prodMk continuous_snd)
  have hk : Continuous k := (hχ.mul (f.continuous.comp continuous_fst)).mul
    (g.continuous.comp continuous_snd)
  have hf : Integrable (f : A → ℂ) μ.measure :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hg : Integrable (g : A → ℂ) μ.measure :=
    g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have hi : Integrable k (μ.measure.prod μ.measure) :=
    (hf.norm.mul_prod hg.norm).mono hk.measurable.aestronglyMeasurable (ae_of_all _ fun p => by
      simp [k, norm_mul])
  calc
    _ = ∫ Y, ∫ W, k (Y, W) ∂μ.measure ∂μ.measure := by
      apply integral_congr_ae
      filter_upwards [] with Y
      rw [pairingFourierSB_apply, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with W
      simp only [k, pairingCharacter_apply]
      ring
    _ = ∫ W, ∫ Y, k (Y, W) ∂μ.measure ∂μ.measure := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with W
      rw [pairingFourierSB_apply, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with Y
      simp only [k, pairingCharacter_apply, hPair Y W]
      ring

end Langlands.HarmonicAnalysis.UnitConjugation
