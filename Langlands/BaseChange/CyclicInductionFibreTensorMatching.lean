import Langlands.BaseChange.CyclicInductionMatchingRingEquiv
import Langlands.Global.FiniteCompletionLocalField
import Langlands.HarmonicAnalysis.Distribution.Basic

/-! # Local matching in the completed tensor product -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory Langlands.JacquetLanglands Langlands.Global
open scoped NumberField TensorProduct

universe uK uL u v

section BasisChange

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Conjugation by an element as a continuous group isomorphism. -/
def continuousInnerEquiv (a : G) : G ≃ₜ* G where
  toMulEquiv := MulAut.conj a
  continuous_toFun := (HarmonicAnalysis.Distribution.conjugationHomeomorph a).continuous
  continuous_invFun := by
    change Continuous ⇑((MulAut.conj a)⁻¹)
    rw [← map_inv]
    exact (HarmonicAnalysis.Distribution.conjugationHomeomorph a⁻¹).continuous

@[simp] theorem continuousInnerEquiv_apply (a x : G) : continuousInnerEquiv a x = a * x * a⁻¹ :=
  rfl

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  [T2Space E] [IsModuleTopology F E] {m d : ℕ}
  [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
  [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]

private theorem areKappaMatching_pullback_basisChange (b b' : Module.Basis (Fin d) F E)
    (κ : Fˣ →* Circle) (σ : E ≃ₐ[F] E) (e₀ : E)
    (μG : Measure (GeneralLinear (m * d) F)) (μH : Measure (GeneralLinear m E))
    (φ : GeneralLinear (m * d) F → ℂ) (f : GeneralLinear m E → ℂ) :
    let cG := continuousInnerEquiv (AuxiliaryTransfer.basisChange b' b m)
    AreKappaMatching b' κ σ e₀ (μG.map cG) μH φ f →
      AreKappaMatching b κ σ e₀ μG μH (φ ∘ cG) f := by
  intro cG h
  let cH := ContinuousMulEquiv.refl (GeneralLinear m E)
  have hμ : μH.map cH = μH := Measure.map_id
  have hComm (γ : GeneralLinear m E) :
      cG (restrictionEmbedding b m γ) = restrictionEmbedding b' m (cH γ) :=
    (AuxiliaryTransfer.restrictionEmbedding_eq_basisChange b' b γ).symm
  have hReg (γ : GeneralLinear m E) (hγ : IsRegularSemisimple (restrictionEmbedding b m γ)) :
      IsRegularSemisimple (cG (restrictionEmbedding b m γ)) := by
    change IsRegularSemisimple
      ((AuxiliaryTransfer.basisChange b' b m) * restrictionEmbedding b m γ *
        (AuxiliaryTransfer.basisChange b' b m)⁻¹)
    simpa only [inv_inv] using
      (isRegularSemisimple_conj_iff (AuxiliaryTransfer.basisChange b' b m)⁻¹ _).2 hγ
  rw [← hμ, ← areWeightedTransferMatching_iff_areKappaMatching] at h
  have hPull := cyclicInductionMatchingTransport F E F E m d cG cH
    (restrictionEmbedding b m) (restrictionEmbedding b' m)
    (isClosedEmbedding_restrictionEmbedding b).continuous.measurable
    (isClosedEmbedding_restrictionEmbedding b').continuous.measurable
    hComm hReg (κ.comp GeneralLinear.determinant) (inductionTransferFactor b' κ σ e₀)
    μG μH φ f h
  have hω : (κ.comp GeneralLinear.determinant).comp cG.toMonoidHom =
      κ.comp GeneralLinear.determinant := by
    apply MonoidHom.ext
    intro g
    change κ (GeneralLinear.determinant (cG g)) = κ (GeneralLinear.determinant g)
    congr 1
    simp [cG, mul_assoc, mul_comm, mul_left_comm]
  have hΔ : inductionTransferFactor b' κ σ e₀ ∘ cH = inductionTransferFactor b κ σ e₀ := by
    funext γ
    change inductionTransferFactor b' κ σ e₀ γ = inductionTransferFactor b κ σ e₀ γ
    simp only [inductionTransferFactor, AuxiliaryTransfer.inductionTransferFactorOne_basis b' b]
  rw [hω, hΔ] at hPull
  exact (areWeightedTransferMatching_iff_areKappaMatching _ _ _ _ _ _ _ _).1 hPull

end BasisChange

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField

/-- The prescribed local matching pulls back to the completed tensor product
with any basis there. The lower coordinate change includes a conjugation
accounting for the change of basis. -/
def CyclicInductionFibreTensorMatchingStatement : Prop :=
  ∀ (K : Type uK) (L : Type uL) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (p : FinitePlace K) (σK : L ≃ₐ[K] L),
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
    ∀ (m d : ℕ) (bD : Module.Basis (Fin d) Fp D) (b : Module.Basis (Fin d) F E)
      (κ : Fˣ →* Circle) (e₀ : E)
      [MeasurableSpace (GeneralLinear (m * d) Fp)] [BorelSpace (GeneralLinear (m * d) Fp)]
      [MeasurableSpace (GeneralLinear m D)] [BorelSpace (GeneralLinear m D)]
      [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
      [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)],
    let _ : Field D := IsField.toField (ψ.toMulEquiv.isField (Field.toIsField E))
    let eH := generalLinearRingEquiv (n := m) ψ hψ hψ'
    let κp := κ.comp (Units.map φ.toMonoidHom)
    let σD : D ≃ₐ[Fp] D := Algebra.TensorProduct.congr AlgEquiv.refl σK
    ∃ x : GeneralLinear (m * d) F,
      let eG := (generalLinearRingEquiv (n := m * d) φ hφ hφ').trans (continuousInnerEquiv x)
      (∀ γ, eG (algebraRestrictionEmbedding bD m γ) = restrictionEmbedding b m (eH γ)) ∧
      (∀ g, IsRegularSemisimple (eG g) ↔ IsRegularSemisimple g) ∧
      ∀ (μG : Measure (GeneralLinear (m * d) Fp)) (μH : Measure (GeneralLinear m D))
        (Φ : GeneralLinear (m * d) F → ℂ) (f : GeneralLinear m E → ℂ),
        AreKappaMatching b κ σ₀ e₀ (μG.map eG) (μH.map eH) Φ f →
        AreWeightedTransferMatching (algebraRestrictionEmbedding bD m)
          (κp.comp GeneralLinear.determinant)
          (inductionTransferFactor bD κp σD (ψ.symm e₀)) μG μH (Φ ∘ eG) (f ∘ eH)

set_option maxHeartbeats 1500000 in
theorem cyclicInductionFibreTensorMatching :
    CyclicInductionFibreTensorMatchingStatement.{uK, uL, u, v} := by
  intro K L _ _ _ _ _ p σK Fp D instTopology instModuleTopology instTopologicalRing
    F E _ _ _ _ _ _ _ _ _ _ φ ψ hφ hφ' hψ hψ' σ₀ hAlg hσ
    m d bD b κ e₀ _ _ _ _ _ _ _ _ instField eH κp σD
  let : T2Space D := T2Space.of_injective_continuous ψ.injective hψ
  let b' := basisUnderRingEquiv φ ψ hAlg bD
  let x := AuxiliaryTransfer.basisChange b b' m
  let aG := generalLinearRingEquiv (n := m * d) φ hφ hφ'
  let cG := continuousInnerEquiv x
  refine ⟨x, ?_, ?_, ?_⟩
  · intro γ
    change cG (aG (restrictionEmbedding bD m γ)) = restrictionEmbedding b m (eH γ)
    have hBasis (l : Fin d) : ψ (bD l) = b' l := by
      apply b'.repr.injective
      ext k
      have hRepr := basisUnderRingEquiv_repr_apply φ ψ hAlg bD (bD l) k
      change b'.repr (ψ (bD l)) k = _ at hRepr
      rw [hRepr, Module.Basis.repr_self, Module.Basis.repr_self]
      by_cases h : l = k <;> simp [h, eq_comm]
    have hComm : aG (restrictionEmbedding bD m γ) = restrictionEmbedding b' m (eH γ) := by
      ext i j
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective i
      obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective j
      rw [generalLinearRingEquiv_apply_apply, restrictionEmbedding_finProd,
        restrictionEmbedding_finProd, Algebra.leftMulMatrix_eq_repr_mul,
        Algebra.leftMulMatrix_eq_repr_mul, generalLinearRingEquiv_apply_apply, ← hBasis, ← map_mul]
      exact (basisUnderRingEquiv_repr_apply φ ψ hAlg bD _ k).symm
    rw [hComm]
    exact (AuxiliaryTransfer.restrictionEmbedding_eq_basisChange b b' (eH γ)).symm
  · intro g
    change IsRegularSemisimple (x * aG g * x⁻¹) ↔ IsRegularSemisimple g
    simpa only [inv_inv] using (isRegularSemisimple_conj_iff x⁻¹ (aG g)).trans
      (generalLinearRingEquiv_isRegularSemisimple_iff φ hφ hφ' g)
  · intro μG μH Φ f hMatch
    have haG : Measurable (aG : GeneralLinear (m * d) Fp → GeneralLinear (m * d) F) :=
      aG.continuous.measurable
    have hcG : Measurable (cG : GeneralLinear (m * d) F → GeneralLinear (m * d) F) :=
      cG.continuous.measurable
    have hMap : (μG.map aG).map cG = μG.map (aG.trans cG) :=
      Measure.map_map hcG haG
    have hBasis :
        AreKappaMatching b' κ σ₀ e₀ (μG.map aG) (μH.map eH) (Φ ∘ cG) f :=
      areKappaMatching_pullback_basisChange b' b κ σ₀ e₀ (μG.map aG) (μH.map eH)
        Φ f (hMap.symm ▸ hMatch)
    have hField := cyclicInductionMatchingRingEquiv Fp D F E m d
      φ ψ hφ hφ' hψ hψ' hAlg bD σD σ₀ hσ κ (ψ.symm e₀) μG μH (Φ ∘ cG) f
    rw [ψ.apply_symm_apply] at hField
    exact (areWeightedTransferMatching_iff_areKappaMatching _ _ _ _ _ _ _ _).2 (hField hBasis)

end Langlands.BaseChange
