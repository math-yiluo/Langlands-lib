import Langlands.BaseChange.CyclicInductionRegularTransferProof
import Langlands.BaseChange.SigmaLiftCharacterIdentity.Localization

/-! # Regular transfer after a restriction coefficient cutoff -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open SigmaLiftCharacterIdentity (coefficients coefficients_conj continuous_coefficients)

universe u v

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option maxHeartbeats 1300000 in
/-- A transfer-compatible upper test can be restricted to the regular locus
of restriction of scalars while retaining its values on a prescribed
regular restriction coefficient fibre. The resulting test has a regularly
supported matching lower test. -/
def CyclicInductionRegularCutoffMatchingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E] [TopologicalSpace E]
    [IsTopologicalRing E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (d m : ℕ),
    IsCyclicAlgebra σ d →
    ∀ (κ : Fˣ →* Circle), κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 →
      σ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
      [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
      (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
      (f : SchwartzBruhat (GeneralLinear m E)),
    IsKappaTransferCompatible b κ σ e₀ μH ⇑f →
    ∀ δ : GeneralLinear (m * d) F, IsRegularSemisimple δ →
      ∃ (g : SchwartzBruhat (GeneralLinear m E)) (φ : SchwartzBruhat (GeneralLinear (m * d) F)),
        Function.support g ⊆ Function.support f ∧
        (∀ γ, coefficients (restrictionEmbedding b m γ) = coefficients δ → g γ = f γ) ∧
        (∀ γ, g γ ≠ 0 → IsRegularSemisimple (restrictionEmbedding b m γ)) ∧
        IsRegularSupported ⇑φ ∧ AreKappaMatching b κ σ e₀ μG μH ⇑φ ⇑g

set_option maxHeartbeats 1500000 in
/-- A clopen cutoff on the lower coefficients is constant on each of the
upper orbits in the transfer-compatibility identity, with the same value
on both sides. Apply regular transfer to the cutoff test. -/
theorem cyclicInductionRegularCutoffMatching :
    CyclicInductionRegularCutoffMatchingStatement.{u, v} := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ σ d m hσ κ hκ b e₀ he₀ hEig _ _ _ _ μG _ μH _ f hf δ hδ
  classical
  let _ := LocalFieldTopology.t2Space F
  let _ := LocalFieldTopology.totallyDisconnectedSpace F
  let _ : T2Space E := (finiteAlgebraTopology F E).1
  obtain ⟨B, hB, hδB, hsep⟩ :=
    exists_isClopen_mem_of_isOpen (isOpen_separable_polynomialOfCoefficients (F := F) (m * d))
      ((isRegularSemisimple_iff_separable_coefficients δ).mp hδ)
  let q := coefficients ∘ restrictionEmbedding b m
  have hq : Continuous q :=
    continuous_coefficients.comp (isClosedEmbedding_restrictionEmbedding b).continuous
  have hqinv (x γ : GeneralLinear m E) : q (x⁻¹ * γ * MonoidHom.id _ x) = q γ := by
    simp only [q, Function.comp_apply, MonoidHom.id_apply, map_mul, map_inv, coefficients_conj]
  let g := ConcordanceLocalization.cutoff (hB.preimage hq) f
  have hsupp : Function.support g = Function.support f ∩ q ⁻¹' B :=
    ConcordanceLocalization.support_cutoff _ _
  have hreg : ∀ γ, g γ ≠ 0 → IsRegularSemisimple (restrictionEmbedding b m γ) := by
    intro γ hγ
    have h : γ ∈ Function.support g := hγ
    rw [hsupp] at h
    exact (isRegularSemisimple_iff_separable_coefficients _).mpr (hsep h.2)
  have hcompat : IsKappaTransferCompatible b κ σ e₀ μH ⇑g := by
    intro x γ γ' hγ hx μT _ _ μT' _ _ ν ν' hν hν' hmap
    have hqeq : q γ' = q γ := by
      change coefficients (restrictionEmbedding b m γ') = coefficients (restrictionEmbedding b m γ)
      rw [hx, coefficients_conj]
    have h := hf x γ γ' hγ hx μT μT' ν ν' hν hν' hmap
    change twistedOrbitalIntegral (MonoidHom.id _) γ' ν' ⇑g =
      _ * twistedOrbitalIntegral (MonoidHom.id _) γ ν ⇑g
    rw [ConcordanceLocalization.orbital_cutoff (MonoidHom.id _) q hq hB hqinv,
      ConcordanceLocalization.orbital_cutoff (MonoidHom.id _) q hq hB hqinv, hqeq]
    by_cases hBγ : q γ ∈ B
    · simpa only [ite_eq_left hBγ] using h
    · simp only [ite_eq_right hBγ, mul_zero]
  obtain ⟨φ, hφ, hmatch⟩ := (cyclicInductionRegularTransfer F E σ d m hσ κ hκ b
    e₀ he₀ hEig μG μH).2 g hreg hcompat
  refine ⟨g, φ, hsupp ▸ Set.inter_subset_left, ?_, hreg, hφ, hmatch⟩
  intro γ hγ
  have h : q γ ∈ B := by
    change coefficients (restrictionEmbedding b m γ) ∈ B
    rwa [hγ]
  exact (ConcordanceLocalization.cutoff_apply _ _ _).trans (ite_eq_left h)

end Langlands.BaseChange
