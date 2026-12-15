import Langlands.BaseChange.CyclicInductionTransferApproximation

/-! # A trace criterion for cyclic induction matching -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands Plancherel Filter _root_.Topology
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical

universe u v w w'

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  glMeasurableSpace glBorelSpace

/-- Matching outside the degree-zero regular elliptic locus extends across
    that locus if each discrete series has an irreducible lift satisfying
    the trace identity on the two tests. -/
def CyclicInductionSpectralMatching : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E]
    [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E] [CharZero E]
    [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (d m : ℕ), IsCyclicAlgebra σ d → 0 < m →
    ∀ (κ : Fˣ →* Circle), κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 → σ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
      (φ : SchwartzBruhat (GeneralLinear (m * d) F)) (f : SchwartzBruhat (GeneralLinear m E)),
    (∀ x, IsRegularSemisimple (restrictionEmbedding b m x) →
      ¬ (IsRegularElliptic x ∧ (determinantOrder E m x).toAdd = 0) →
      KappaMatchAt b κ σ e₀ μG μH φ f x) →
    (∀ (W : Type w') [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ (GeneralLinear m E) W)
      (hτ : IsSquareIntegrable τ), τ.IsIrreducible →
      ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module ℂ V)
        (π : Representation ℂ (GeneralLinear (m * d) F) V) (hπ : IsAdmissible π)
        (A : Module.End ℂ V) (c : ℂ), π.IsIrreducible ∧ IsKappaLift b κ σ e₀ τ hτ.isAdmissible π hπ A c ∧
        twistedDistribution μG π hπ A φ = c * Character.distribution μH τ hτ.isAdmissible f) →
    AreKappaMatching b κ σ e₀ μG μH φ f

set_option maxHeartbeats 1300000 in
theorem cyclicInductionSpectralMatching : CyclicInductionSpectralMatching.{u,v,w,w'} := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ _ σ d m hσ hm κ hκ b e₀ he₀ heig μG _ μH _ φ f hoff htrace δ hδ
  by_cases h : IsRegularElliptic δ ∧ (determinantOrder E m δ).toAdd = 0
  case neg => exact hoff δ hδ h
  obtain ⟨U,g,hU,hmono,he,hg,hzero,hin,ht⟩ := cyclicInductionTransferApproximation.{u,v,w,w'}
    F E σ d m hσ κ hκ b e₀ he₀ heig δ hδ μG μH φ f
  have hr (j x) (hx : x ∈ U j) : IsRegularSemisimple (restrictionEmbedding b m x) :=
    show x ∈ {x | IsRegularSemisimple (restrictionEmbedding b m x)} from
      he ▸ Set.mem_iUnion.mpr ⟨j,hx⟩
  obtain ⟨j₀,hj₀⟩ := Set.mem_iUnion.mp (show δ ∈ ⋃ j, U j by rw [he]; exact hδ)
  intro μT _ _ μT' _ _ ν ν' hν hν' heq
  apply sub_eq_zero.mp
  rw [← hin j₀ δ hj₀ μT μT' ν ν' hν hν' heq]
  refine cyclicInductionRegularStabilization.{v,w'} E m hm μH g hg ?_ ?_ δ h.1 h.2 j₀ ?_ μT ν hν
  · intro j x _ hx μx _ _ νx hνx
    by_cases hj : x ∈ U j
    · obtain ⟨μx',_,_,νx',hνx',heqx⟩ := exists_restrictionCentralizer_measures b μG x (hr j x hj) μx
      rw [hin j x hj μx μx' νx νx' hνx hνx' heqx,
        hoff x (hr j x hj) hx μx μx' νx νx' hνx hνx' heqx, sub_self]
    exact hzero j x hj μx νx hνx
  · intro W _ _ τ hτ hτi
    obtain ⟨V,_,_,π,hπ,A,c,hπi,hl,hc⟩ := htrace W τ hτ hτi
    have hlim := ht hπi hl hτi
    rw [hc, sub_self] at hlim
    simpa only [inv_mul_cancel_left₀ hl.1, mul_zero] using hlim.const_mul c⁻¹
  · filter_upwards [(hU j₀).isOpen.mem_nhds hj₀] with x hx
    intro j hj μx _ _ νx hνx
    obtain ⟨μx',_,_,νx',hνx',heqx⟩ := exists_restrictionCentralizer_measures b μG x (hr j₀ x hx) μx
    rw [hin j x (hmono hj hx) μx μx' νx νx' hνx hνx' heqx,
      hin j₀ x hx μx μx' νx νx' hνx hνx' heqx]

end Langlands.BaseChange
