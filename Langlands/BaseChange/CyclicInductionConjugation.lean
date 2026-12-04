import Langlands.BaseChange.CyclicInductionNormalization
import Langlands.BaseChange.CyclicInductionRegularFactor
import Langlands.TraceFormula.TwistedOrbitalConjugation

/-! # Conjugation of the stable representative in cyclic induction -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands

universe u v

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private theorem weightedOrbitalIntegral_map_conj_of_weight_one {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (ω : G →* Circle) (δ x : G)
    (hx : ω x = 1)
    (hω : ∀ t ∈ twistedCentralizer (MonoidHom.id G) δ, ω t = 1)
    (hω' : ∀ t ∈ twistedCentralizer (MonoidHom.id G) (twistedConj (MonoidHom.id G) x δ), ω t = 1)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))) (f : G → ℂ) :
    weightedOrbitalIntegral ω (twistedConj (MonoidHom.id G) x δ) hω'
      (Measure.map (TraceFormula.twistedQuotientConj (MonoidHom.id G) x δ) ν) f =
      weightedOrbitalIntegral ω δ hω ν f := by
  let e := (TraceFormula.twistedQuotientConj (MonoidHom.id G) x δ).toMeasurableEquiv
  change (∫ q, weightedOrbitFunction ω (twistedConj (MonoidHom.id G) x δ) hω' f q
    ∂Measure.map e ν) = ∫ q, weightedOrbitFunction ω δ hω f q ∂ν
  rw [integral_map_equiv e]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h t =>
    change (ω (x⁻¹ * t) : ℂ) * f ((x⁻¹ * t)⁻¹ * (x⁻¹ * δ * x) * (x⁻¹ * t)) =
      (ω t : ℂ) * f (t⁻¹ * δ * t)
    rw [show (x⁻¹ * t)⁻¹ * (x⁻¹ * δ * x) * (x⁻¹ * t) = t⁻¹ * δ * t by group,
      map_mul, map_inv, hx, inv_one, one_mul]

private theorem charpoly_conj_units {n : ℕ} {K : Type*} [Field K] (x γ : GL (Fin n) K) :
    ((x⁻¹ * γ * x : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).charpoly =
      (γ : Matrix (Fin n) (Fin n) K).charpoly := by
  have h1 : ((x⁻¹ * γ * x : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((x⁻¹ * γ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (x : Matrix (Fin n) (Fin n) K) :=
    Units.val_mul _ _
  rw [h1, Matrix.charpoly_mul_comm, ← Units.val_mul, mul_inv_cancel_left]

open Langlands.Unramified

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [FiniteDimensional F.Carrier E.Carrier]
  {d m : ℕ} (b : Module.Basis (Fin d) F.Carrier E.Carrier)

/-- When restriction is regular semisimple and the determinant weight has the norm kernel,
matching at a conjugate in the inducing group gives matching at the original element. -/
def CyclicInductionMatchingConjugationAt : Prop :=
  ∀ (κ : F.Carrierˣ →* Circle), κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier →
  ∀ (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (e : E.Carrier)
    (μG : Measure (GeneralLinear (m * d) F.Carrier)) [μG.IsMulLeftInvariant]
    (μH : Measure (GeneralLinear m E.Carrier)) [μH.IsMulLeftInvariant]
    (φ : GeneralLinear (m * d) F.Carrier → ℂ) (f : GeneralLinear m E.Carrier → ℂ)
    (x γ : GeneralLinear m E.Carrier),
    IsRegularSemisimple (restrictionEmbedding b m γ) →
    KappaMatchAt b κ σ e μG μH φ f (x⁻¹ * γ * x) →
      KappaMatchAt b κ σ e μG μH φ f γ

set_option maxHeartbeats 2300000 in
theorem cyclicInductionMatchingConjugation : CyclicInductionMatchingConjugationAt F E (m := m) b := by
  intro κ hκ σ e μG _ μH _ φ f x γ hγ hMatch μTH _ _ μTG _ _ νH νG hνH hνG hμ
  let H := GeneralLinear m E.Carrier
  let G := GeneralLinear (m * d) F.Carrier
  let i := restrictionEmbedding b m
  let g := i γ
  let y := i x
  let γ' := twistedConj (MonoidHom.id H) x γ
  let g' := twistedConj (MonoidHom.id G) y g
  have hMatch' : KappaMatchAt b κ σ e μG μH φ f γ' := hMatch
  have hG : i γ' = g' := by
    show i (x⁻¹ * γ * x) = y⁻¹ * g * y
    simp only [i, g, y, map_mul, map_inv]
  have hReg' : IsRegularSemisimple (i γ') := by
    rw [hG]
    show ((y⁻¹ * g * y : G) : Matrix (Fin (m * d)) (Fin (m * d)) F.Carrier).charpoly.Separable
    rw [charpoly_conj_units]
    exact hγ
  let eH := TraceFormula.twistedCentralizerConj (MonoidHom.id H) x γ
  let eG := TraceFormula.twistedCentralizerConj (MonoidHom.id G) y g
  let qH := TraceFormula.twistedQuotientConj (MonoidHom.id H) x γ
  let qG := TraceFormula.twistedQuotientConj (MonoidHom.id G) y g
  let μTH' := Measure.map eH μTH
  let μTG' := Measure.map eG μTG
  let νH' := Measure.map qH νH
  let νG' := Measure.map qG νG
  have hHaarH : μTH'.IsHaarMeasure := eH.isHaarMeasure_map μTH
  have hHaarG : μTG'.IsHaarMeasure := eG.isHaarMeasure_map μTG
  have hRightH : μTH'.IsMulRightInvariant :=
    map_twistedCentralizerConj_isMulRightInvariant (MonoidHom.id H) x γ μTH
  have hRightG : μTG'.IsMulRightInvariant :=
    map_twistedCentralizerConj_isMulRightInvariant (MonoidHom.id G) y g μTG
  have hνH' := isCompatible_twistedQuotientConj (MonoidHom.id H) x γ μTH μH νH hνH
  have hνG' := isCompatible_twistedQuotientConj (MonoidHom.id G) y g μTG μG νG hνG
  have hAssoc : Measure.map (fun t : glCentralizer γ' => i t.val) μTH' =
      Measure.map (fun t : glCentralizer g' => t.val) μTG' := by
    let c (t : G) : G := y⁻¹ * t * y
    have hc : Measurable c := ((continuous_const.mul continuous_id).mul continuous_const).measurable
    have hi : Continuous i := (isClosedEmbedding_padicRestrictionEmbedding F E b).continuous
    have hH1 : Measurable (fun t : glCentralizer γ => i t.val) :=
      (hi.comp continuous_subtype_val).measurable
    have hH2 : Measurable (fun t : glCentralizer γ' => i t.val) :=
      (hi.comp continuous_subtype_val).measurable
    calc Measure.map (fun t : glCentralizer γ' => i t.val) μTH'
        = Measure.map ((fun t : glCentralizer γ' => i t.val) ∘ eH) μTH :=
          Measure.map_map hH2 eH.continuous.measurable
      _ = Measure.map (c ∘ (fun t : glCentralizer γ => i t.val)) μTH := by
          congr 1
          funext t
          change i (x⁻¹ * t.val * x) = y⁻¹ * i t.val * y
          rw [map_mul, map_mul, map_inv]
      _ = Measure.map c (Measure.map (fun t : glCentralizer γ => i t.val) μTH) :=
          (Measure.map_map hc hH1).symm
      _ = Measure.map c (Measure.map (fun t : glCentralizer g => t.val) μTG) :=
          congrArg (Measure.map c) hμ
      _ = Measure.map (c ∘ (fun t : glCentralizer g => t.val)) μTG :=
          Measure.map_map hc measurable_subtype_coe
      _ = Measure.map ((fun t : glCentralizer g' => t.val) ∘ eG) μTG := rfl
      _ = Measure.map (fun t : glCentralizer g' => t.val) μTG' :=
          (Measure.map_map measurable_subtype_coe eG.continuous.measurable).symm
  have hω : ∀ t ∈ glCentralizer g, (κ.comp GeneralLinear.determinant) t = 1 :=
    fun _ ht => kappa_det_eq_one_of_mem_centralizer_restrictionEmbedding b κ hκ γ hγ ht
  have hω' : ∀ t ∈ glCentralizer g', (κ.comp GeneralLinear.determinant) t = 1 := by
    rw [← hG]
    exact fun _ ht => kappa_det_eq_one_of_mem_centralizer_restrictionEmbedding b κ hκ γ' hReg' ht
  have hy : (κ.comp GeneralLinear.determinant) y = 1 := by
    change GeneralLinear.determinant y ∈ κ.ker
    rw [hκ, show GeneralLinear.determinant y = LocalClassField.normUnits _ _ (GeneralLinear.determinant x)
      from determinant_restrictionEmbedding b x]
    exact ⟨GeneralLinear.determinant x, rfl⟩
  have hO : kappaOrbitalIntegral κ g' νG' φ = kappaOrbitalIntegral κ g νG φ := by
    unfold kappaOrbitalIntegral
    rw [dite_eq_left hω', dite_eq_left hω]
    exact weightedOrbitalIntegral_map_conj_of_weight_one (κ.comp GeneralLinear.determinant) g y
      hy hω hω' νG φ
  unfold KappaMatchAt at hMatch'
  change (∀ (μ₀ : Measure (glCentralizer γ')) [μ₀.IsHaarMeasure] [μ₀.IsMulRightInvariant]
    (μ₁ : Measure (glCentralizer (i γ'))) [μ₁.IsHaarMeasure] [μ₁.IsMulRightInvariant]
    (ν₀ : Measure (LeftQuotient (glCentralizer γ')))
    (ν₁ : Measure (LeftQuotient (glCentralizer (i γ')))),
    IsCompatible _ μH μ₀ ν₀ → IsCompatible _ μG μ₁ ν₁ →
    Measure.map (fun t : glCentralizer γ' => i t.val) μ₀ =
      Measure.map (fun t : glCentralizer (i γ') => t.val) μ₁ →
    inductionTransferFactor b κ σ e γ' * kappaOrbitalIntegral κ (i γ') ν₁ φ =
      orbitalIntegral γ' ν₀ f) at hMatch'
  rw [hG] at hMatch'
  have heq := @hMatch' μTH' hHaarH hRightH μTG' hHaarG hRightG νH' νG' hνH' hνG' hAssoc
  rw [show inductionTransferFactor b κ σ e γ' = inductionTransferFactor b κ σ e γ from
    inductionTransferFactor_conj b κ σ e γ x, hO] at heq
  exact heq.trans (twistedOrbitalIntegral_twistedQuotientConj (MonoidHom.id H) x γ νH f)

end Langlands.BaseChange
