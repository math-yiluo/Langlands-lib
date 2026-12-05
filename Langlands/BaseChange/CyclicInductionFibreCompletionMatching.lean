import Langlands.BaseChange.CyclicInductionFibreLocalTransport
import Langlands.BaseChange.CyclicInductionFibreTensorMatching

/-! # Local matching with measures on the actual completions -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory Langlands.Global Langlands.JacquetLanglands
open Langlands.Global.AdelicFunctoriality
open scoped NumberField FiniteExtension TensorProduct

universe u v

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField

private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) :=
  borel _

private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) :=
  ⟨rfl⟩

private theorem map_continuousMulEquiv_trans
    {G H J : Type*} [Mul G] [Mul H] [Mul J]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    [TopologicalSpace J] [MeasurableSpace J] [BorelSpace J]
    (μ : Measure G) (a : G ≃ₜ* H) (b : H ≃ₜ* J) :
    (μ.map a).map b = μ.map (a.trans b) :=
  Measure.map_map b.continuous.measurable a.continuous.measurable

set_option maxHeartbeats 1500000 in
/-- The maps used to read the spectral components on the prescribed local fields
also transport local matching to the completed tensor product. -/
def CyclicInductionFibreCompletionMatchingStatement : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (p : FinitePlace K) (w : AdelicFunctoriality.FinitePlacesAbove L p)
    (hw : ∀ q : AdelicFunctoriality.FinitePlacesAbove L p, q = w)
    (σK : L ≃ₐ[K] L),
    let Fp := p.adicCompletion K
    let D := Fp ⊗[K] L
    let _ : TopologicalSpace D := moduleTopology Fp D
    let _ : IsModuleTopology Fp D := ⟨rfl⟩
    let _ : IsTopologicalRing D := IsModuleTopology.isTopologicalRing Fp D
    ∀ (F : Type u) (E : Type v) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [Field E] [TopologicalSpace E] [IsTopologicalRing E]
      [T2Space E] [Algebra F E] [IsModuleTopology F E]
      (φ : Fp ≃+* F) (ψ : D ≃+* E)
      (hφ : Continuous φ) (hφ' : Continuous φ.symm) (hψ : Continuous ψ) (hψ' : Continuous ψ.symm)
      (σ₀ : E ≃ₐ[F] E),
      (∀ a : Fp, ψ (a ⊗ₜ[K] (1 : L)) = algebraMap F E (φ a)) →
      (∀ y : D, ψ (Algebra.TensorProduct.congr (AlgEquiv.refl : Fp ≃ₐ[K] Fp) σK y) =
        σ₀ (ψ y)) →
    ∀ (m d n : ℕ) (hn : n + 1 = m * d)
      (bD : Module.Basis (Fin d) Fp D) (b : Module.Basis (Fin d) F E)
      (κ : Fˣ →* Circle) (e₀ : E),
    let θ := ψ.symm.trans (tensorUniqueCompletion p w hw).toRingEquiv
    let hθ := fibreUpperCompletion_bicontinuous p w hw ψ ⟨hψ, hψ'⟩
    let eH := (generalLinearRingEquiv (n := m) θ hθ.1 hθ.2).symm
    let hT := tensorUniqueCompletion_bicontinuous p w hw
    let eT := generalLinearRingEquiv (n := m) (tensorUniqueCompletion p w hw).toRingEquiv hT.1 hT.2
    let q := GeneralLinear.reindexContinuous (R := Fp) (finCongr hn)
    let _ : Field D := IsField.toField (ψ.toMulEquiv.isField (Field.toIsField E))
    let κp := κ.comp (Units.map φ.toMonoidHom)
    let σD : D ≃ₐ[Fp] D := Algebra.TensorProduct.congr AlgEquiv.refl σK
    ∃ x : GeneralLinear (m * d) F,
      let eG := (fibreReindexedGroupEquiv p φ hφ hφ' hn).symm.trans (continuousInnerEquiv x)
      (∀ γ, eG (q.symm (algebraRestrictionEmbedding bD m γ)) =
        restrictionEmbedding b m (eH (eT γ))) ∧
      (∀ g, IsRegularSemisimple (eG (q.symm g)) ↔ IsRegularSemisimple g) ∧
      ∀ (μG : Measure (GeneralLinear (n + 1) Fp))
        (μH : Measure (GeneralLinear m (w.1.adicCompletion L)))
        (Φ : GeneralLinear (m * d) F → ℂ) (f : GeneralLinear m E → ℂ),
        AreKappaMatching b κ σ₀ e₀ (μG.map eG) (μH.map eH) Φ f →
        AreWeightedTransferMatching (algebraRestrictionEmbedding bD m)
          (κp.comp GeneralLinear.determinant)
          (inductionTransferFactor bD κp σD (ψ.symm e₀)) (μG.map q) (μH.map eT.symm)
          ((Φ ∘ eG) ∘ q.symm) ((f ∘ eH) ∘ eT)

set_option maxHeartbeats 2000000 in
theorem cyclicInductionFibreCompletionMatching :
    CyclicInductionFibreCompletionMatchingStatement.{u, v} := by
  intro K L _ _ _ _ _ p w hw σK Fp D instTopology instModuleTopology instTopologicalRing
    F E _ _ _ _ _ _ _ _ _ _ φ ψ hφ hφ' hψ hψ' σ₀ hAlg hσ
    m d n hn bD b κ e₀ θ hθ eH hT eT q instField κp σD
  obtain ⟨x, hComm, hReg, hMatch⟩ :=
    cyclicInductionFibreTensorMatching K L p σK F E φ ψ hφ hφ' hψ hψ' σ₀ hAlg hσ
      m d bD b κ e₀
  refine ⟨x, ?_⟩
  intro eG
  let eG' := (generalLinearRingEquiv (n := m * d) φ hφ hφ').trans (continuousInnerEquiv x)
  let eH' := generalLinearRingEquiv (n := m) ψ hψ hψ'
  have hg : eG = q.trans eG' := by
    have hq : (fibreReindexedGroupEquiv p φ hφ hφ' hn).symm =
        q.trans (generalLinearRingEquiv φ hφ hφ') := by
      ext g i j
      rfl
    change (fibreReindexedGroupEquiv p φ hφ hφ' hn).symm.trans (continuousInnerEquiv x) =
      q.trans eG'
    rw [hq]
    rfl
  have hh : eH = eT.symm.trans eH' := by
    ext g i j
    rfl
  have hgApply (g : GeneralLinear (m * d) Fp) : eG (q.symm g) = eG' g := by
    rw [hg]
    change eG' (q (q.symm g)) = eG' g
    rw [q.apply_symm_apply]
  have hhApply (g : GeneralLinear m D) : eH (eT g) = eH' g := by
    rw [hh]
    change eH' (eT.symm (eT g)) = eH' g
    rw [eT.symm_apply_apply]
  refine ⟨fun γ => ?_, fun g => ?_, ?_⟩
  · rw [hgApply, hhApply]
    exact hComm γ
  · rw [hgApply]
    exact hReg g
  intro μG μH Φ f h
  have hμG := map_continuousMulEquiv_trans μG q eG'
  have hμH := map_continuousMulEquiv_trans μH eT.symm eH'
  rw [← hg] at hμG
  rw [← hh] at hμH
  have hΦ : (Φ ∘ eG) ∘ q.symm = Φ ∘ eG' :=
    funext fun g => congrArg Φ (hgApply g)
  have hf : (f ∘ eH) ∘ eT = f ∘ eH' :=
    funext fun g => congrArg f (hhApply g)
  rw [hΦ, hf]
  exact hMatch (μG.map q) (μH.map eT.symm) Φ f (hμG.symm ▸ hμH.symm ▸ h)

end Langlands.BaseChange
