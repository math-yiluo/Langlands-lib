import Langlands.BaseChange.CyclicInductionRegularCutoffMatching
import Langlands.BaseChange.CyclicInductionAlgebraMatching

/-! # Regularization of the selecting test in completion coordinates -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open SigmaLiftCharacterIdentity (coefficients coefficients_conj)

universe u v uK

section Local

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {E : Type v} [Field E] [Algebra F E] [FiniteDimensional F E] [TopologicalSpace E]
  [IsTopologicalRing E] [IsModuleTopology F E]
  {Fp : Type uK} [Field Fp] [TopologicalSpace Fp] [IsTopologicalRing Fp]
  {A : Type uK} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {m d : ℕ}
  [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
  [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
  [MeasurableSpace (GeneralLinear (m * d) Fp)] [BorelSpace (GeneralLinear (m * d) Fp)]
  [MeasurableSpace (GeneralLinear m A)] [BorelSpace (GeneralLinear m A)]

/-- In completion coordinates respecting restriction and matching, a
transfer-compatible selecting test can be replaced by a regularly
supported matching pair which keeps the selecting values above one
regular lower conjugacy class. -/
def CyclicInductionDistinguishedRegularTransferStatement
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {E : Type v} [Field E] [Algebra F E] [FiniteDimensional F E] [TopologicalSpace E]
    [IsTopologicalRing E] [IsModuleTopology F E] {Fp : Type uK} [Field Fp] [TopologicalSpace Fp]
    [IsTopologicalRing Fp] {A : Type uK} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    {m d : ℕ} [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    [MeasurableSpace (GeneralLinear (m * d) Fp)] [BorelSpace (GeneralLinear (m * d) Fp)]
    [MeasurableSpace (GeneralLinear m A)] [BorelSpace (GeneralLinear m A)] : Prop :=
  ∀ (σ : E ≃ₐ[F] E), IsCyclicAlgebra σ d →
    ∀ (κ : Fˣ →* Circle), κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 →
      σ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ (eG : GeneralLinear (m * d) Fp ≃ₜ* GeneralLinear (m * d) F)
      (eH : GeneralLinear m A ≃ₜ* GeneralLinear m E)
      (embed : GeneralLinear m A →* GeneralLinear (m * d) Fp),
    (∀ γ, eG (embed γ) = restrictionEmbedding b m (eH γ)) →
    (∀ g, IsRegularSemisimple (eG g) ↔ IsRegularSemisimple g) →
    ∀ (ω : GeneralLinear (m * d) Fp →* Circle) (Δ : GeneralLinear m A → ℂ)
      (μG : Measure (GeneralLinear (m * d) Fp)) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear m A)) [μH.IsHaarMeasure],
    (∀ (Φ : GeneralLinear (m * d) F → ℂ) (f : GeneralLinear m E → ℂ),
      AreKappaMatching b κ σ e₀ (μG.map eG) (μH.map eH) Φ f →
      AreWeightedTransferMatching embed ω Δ μG μH (Φ ∘ eG) (f ∘ eH)) →
    ∀ (f : SchwartzBruhat (GeneralLinear m E)), IsKappaTransferCompatible b κ σ e₀ (μH.map eH) f →
    ∀ δ : GeneralLinear (m * d) Fp, IsRegularSemisimple δ →
    ∃ (φp : SchwartzBruhat (GeneralLinear (m * d) Fp)) (fp : SchwartzBruhat (GeneralLinear m A)),
      IsRegularSupported ⇑φp ∧ (∀ γ, fp γ ≠ 0 → IsRegularSemisimple (embed γ)) ∧
      AreWeightedTransferMatching embed ω Δ μG μH ⇑φp ⇑fp ∧
      Function.support fp ⊆ Function.support (f ∘ eH) ∧
      ∀ γ (x : GeneralLinear (m * d) Fp), embed γ = x⁻¹ * δ * x → fp γ = f (eH γ)

set_option maxHeartbeats 1500000 in
/-- Apply the restriction coefficient cutoff after transporting the lower
representative and then pull both tests back. -/
theorem cyclicInductionDistinguishedRegularTransfer :
    CyclicInductionDistinguishedRegularTransferStatement (F := F) (E := E)
      (Fp := Fp) (A := A) (m := m) (d := d) := by
  intro σ hσ κ hκ b e₀ he₀ hEig eG eH embed hComm hReg ω Δ μG _ μH _ hMatch f hf δ hδ
  have : (μG.map eG).IsHaarMeasure := eG.isHaarMeasure_map μG
  have : (μH.map eH).IsHaarMeasure := eH.isHaarMeasure_map μH
  obtain ⟨f', Φ, hsub, hkeep, hF, hΦ, hM⟩ :=
    cyclicInductionRegularCutoffMatching F E σ d m hσ κ hκ b e₀ he₀ hEig
      (μG.map eG) (μH.map eH) f hf (eG δ) ((hReg δ).mpr hδ)
  let φp := Hecke.TestFunction.pullback eG.toHomeomorph Φ
  let fp := Hecke.TestFunction.pullback eH.toHomeomorph f'
  refine ⟨φp, fp, ?_, ?_, hMatch Φ f' hM, ?_, ?_⟩
  · intro g hg
    exact (hReg g).mp (hΦ _ hg)
  · intro γ hγ
    apply (hReg (embed γ)).mp
    rw [hComm]
    exact hF _ hγ
  · intro γ hγ
    exact hsub hγ
  · intro γ x hx
    apply hkeep (eH γ)
    rw [← hComm, hx, map_mul, map_mul, map_inv, coefficients_conj]

end Local

end Langlands.BaseChange
