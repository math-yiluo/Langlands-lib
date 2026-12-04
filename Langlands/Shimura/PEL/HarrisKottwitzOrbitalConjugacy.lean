import Langlands.Shimura.PEL.HarrisKottwitzConjugationGeometry
import Langlands.Shimura.PEL.HarrisKottwitzTraceDensityTransport
import Langlands.TraceFormula.TwistedOrbitalConjugation
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Independence of ordinary real orbital measures under conjugacy -/

noncomputable section

open NumberField Algebra MeasureTheory MeasureTheory.Measure Topology
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

section BorelTransport

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [MeasurableSpace Γ] [BorelSpace Γ]
  {Θ : Type*} [FunLike Θ Γ Γ] [MonoidHomClass Θ Γ Γ] (θ : Θ) (x δ : Γ)
  [MeasurableSpace (twistedCentralizer θ δ)] [BorelSpace (twistedCentralizer θ δ)]
  [MeasurableSpace (twistedCentralizer θ (twistedConj θ x δ))]
  [BorelSpace (twistedCentralizer θ (twistedConj θ x δ))]
  [MeasurableSpace (LeftQuotient (twistedCentralizer θ δ))]
  [BorelSpace (LeftQuotient (twistedCentralizer θ δ))]
  [MeasurableSpace (LeftQuotient (twistedCentralizer θ (twistedConj θ x δ)))]
  [BorelSpace (LeftQuotient (twistedCentralizer θ (twistedConj θ x δ)))]
  (μ : Measure (twistedCentralizer θ δ)) [μ.IsMulRightInvariant]

/-- Right invariance is transported by conjugation of the centralizers, for
any Borel structures on them. -/
theorem map_twistedCentralizerConj_isMulRightInvariant_borel :
    (Measure.map (twistedCentralizerConj θ x δ) μ).IsMulRightInvariant := by
  constructor
  intro g
  let e := twistedCentralizerConj θ x δ
  have he : Measurable (e : _ → _) := e.continuous.measurable
  change Measure.map (· * g) (Measure.map e μ) = Measure.map e μ
  rw [Measure.map_map (measurable_mul_const g) he]
  have heq : (· * g) ∘ e = e ∘ (· * e.symm g) := by
    funext c
    simp only [Function.comp_apply, map_mul, e.apply_symm_apply]
  rw [heq, ← Measure.map_map he (measurable_mul_const _), map_mul_right_eq_self]

attribute [local instance] map_twistedCentralizerConj_isMulRightInvariant_borel

theorem quotientAverage_twistedQuotientConj_borel
    (f : Γ → ℂ) (q : LeftQuotient (twistedCentralizer θ δ)) :
    quotientAverage (twistedCentralizer θ (twistedConj θ x δ))
      (Measure.map (twistedCentralizerConj θ x δ) μ) f (twistedQuotientConj θ x δ q) =
      quotientAverage (twistedCentralizer θ δ) μ (fun g => f (x⁻¹ * g)) q := by
  induction q using Quotient.inductionOn with
  | h g =>
    rw [twistedQuotientConj_mk, quotientAverage_mk, quotientAverage_mk]
    let e := (twistedCentralizerConj θ x δ).toHomeomorph.toMeasurableEquiv
    change (∫ h, f (h.val * (x⁻¹ * g)) ∂Measure.map e μ) = _
    rw [integral_map_equiv e]
    change (∫ h : twistedCentralizer θ δ, f ((x⁻¹ * h.val * x) * (x⁻¹ * g)) ∂μ) = _
    simp only [mul_assoc, mul_inv_cancel_left]

/-- Quotient compatibility is preserved by conjugation of the centralizers,
for any Borel structures on them. -/
theorem isCompatible_twistedQuotientConj_borel (μG : Measure Γ) [μG.IsMulLeftInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ)))
    (hν : IsCompatible (twistedCentralizer θ δ) μG μ ν) :
    IsCompatible (twistedCentralizer θ (twistedConj θ x δ)) μG
      (Measure.map (twistedCentralizerConj θ x δ) μ)
      (Measure.map (twistedQuotientConj θ x δ) ν) where
  nonzero := (Measure.map_ne_zero_iff
    (twistedQuotientConj θ x δ).continuous.measurable.aemeasurable).2 hν.nonzero
  regular := by
    have := hν.regular
    exact Measure.Regular.map (twistedQuotientConj θ x δ)
  right_invariant g := by
    let e := twistedQuotientConj θ x δ
    let r := rightTranslate (twistedCentralizer θ δ) g
    let r' := rightTranslate (twistedCentralizer θ (twistedConj θ x δ)) g
    refine ⟨r'.continuous.measurable, ?_⟩
    change Measure.map r' (Measure.map e ν) = Measure.map e ν
    have he : r' ∘ e = e ∘ r := by
      funext q
      induction q using Quotient.inductionOn with
      | h a =>
        dsimp only [e, r, r', Function.comp_apply]
        simp only [twistedQuotientConj_mk, rightTranslate_mk, mul_assoc]
    rw [Measure.map_map r'.continuous.measurable e.continuous.measurable, he,
      ← Measure.map_map e.continuous.measurable r.continuous.measurable,
      (hν.right_invariant g).map_eq]
  averaging_integrable f hf hc := by
    apply (integrable_map_equiv (twistedQuotientConj θ x δ).toMeasurableEquiv _).2
    change Integrable (fun q => quotientAverage _
      (Measure.map (twistedCentralizerConj θ x δ) μ) f (twistedQuotientConj θ x δ q)) ν
    simpa only [quotientAverage_twistedQuotientConj_borel] using
      hν.averaging_integrable (fun a => f (x⁻¹ * a)) (hf.comp (continuous_const.mul continuous_id))
        (hc.comp_homeomorph (Homeomorph.mulLeft x⁻¹))
  integral_formula f hf hc := by
    let e := (twistedQuotientConj θ x δ).toMeasurableEquiv
    change (∫ q, quotientAverage _ (Measure.map (twistedCentralizerConj θ x δ) μ) f q
        ∂Measure.map e ν) = _
    rw [integral_map_equiv e]
    change (∫ q, quotientAverage _ (Measure.map (twistedCentralizerConj θ x δ) μ) f
        (twistedQuotientConj θ x δ q) ∂ν) = _
    simp only [quotientAverage_twistedQuotientConj_borel]
    rw [hν.integral_formula (fun a => f (x⁻¹ * a)) (hf.comp (continuous_const.mul continuous_id))
      (hc.comp_homeomorph (Homeomorph.mulLeft x⁻¹))]
    exact (measurePreserving_mul_left μG x⁻¹).integral_comp
      (Homeomorph.mulLeft x⁻¹).toMeasurableEquiv.measurableEmbedding f

end BorelTransport

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
local notation "B" => (productMatrixTraceForm (I := E →+* ℝ) (n := n))
local notation "V" γ:max => skewCommutant
  (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished) (pointMatrices D C γ)

variable [Module.Finite ℚ A]

/-- Integrability and the ordinary orbital integral are invariant under
conjugacy when the centralizer measures have the same positive trace density. -/
theorem orbitalValues_conj {μ : Measure G₁} [IsHaarMeasure μ]
    {γ δ : G} (hγ : IsSemisimple D C γ) (hconj : IsConj γ δ)
    {c c' : ℝ} (hc : 0 < c) (hcc' : c = c')
    (O : OrbitalMeasures D C μ γ c) (O' : OrbitalMeasures D C μ δ c') (f : G → ℂ) :
    (Integrable (twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ) (orbitalTest D γ f))
      O.quotient ↔ Integrable
        (twistedOrbitFunction (MonoidHom.id G₁) (normalized σ δ) (orbitalTest D δ f)) O'.quotient) ∧
      orbitalIntegral (normalized σ γ) O.quotient (orbitalTest D γ f) =
        orbitalIntegral (normalized σ δ) O'.quotient (orbitalTest D δ f) := by
  subst c'
  letI : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  letI : T2Space G₁ := t2Space_normOne σ
  letI : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  letI : IsHaarMeasure O.centralizer := O.haar
  letI : IsMulRightInvariant O.centralizer := O.rightInvariant
  have hδ := isSemisimple_of_isStablyConjugate D C (isStablyConjugate_of_isConj D hconj) hγ
  obtain ⟨x, hx⟩ := exists_normOne_conjugator D hconj
  let a := normalized σ γ
  let θ := MonoidHom.id G₁
  let H (b : G₁) := twistedCentralizer θ b
  let Q (b : G₁) := LeftQuotient (H b)
  letI measurableH (b : G₁) : MeasurableSpace (H b) := borel (H b)
  letI borelH (b : G₁) : BorelSpace (H b) := ⟨rfl⟩
  letI measurableQ (b : G₁) : MeasurableSpace (Q b) := borel (Q b)
  letI borelQ (b : G₁) : BorelSpace (Q b) := ⟨rfl⟩
  have hnormalize : normalized σ δ = twistedConj θ x a := by
    change normalized σ δ = x⁻¹ * normalized σ γ * x
    rw [hx, normalized_conj D]
  have htest : orbitalTest D δ f = orbitalTest D γ f := by
    funext g
    unfold orbitalTest
    rw [hx, scale_conj D]
  have hB : ((productMatrixTraceForm (I := E →+* ℝ) (n := n)).restrict (V δ)).Nondegenerate :=
    productMatrixTraceForm_nondegenerate_skewCommutant
      (fun τ => if τ = C.distinguished then n - 1 else n)
      (pointMatrixUnit D C δ) (multiplier σ δ) hδ (pointMatrices_similitude D C δ)
  have hcompare (b : G₁) (hb : b = twistedConj θ x a)
      (η : Measure (H b)) [IsHaarMeasure η] [IsMulRightInvariant η]
      (ν : Measure (Q b))
      (hη : HasTraceDensity η (fun g => pointMatrices D C g.val.val) (V δ) c)
      (hν : IsCompatible (H b) μ η ν) :
      (Integrable (twistedOrbitFunction θ a (orbitalTest D γ f)) O.quotient ↔
        Integrable (twistedOrbitFunction θ b (orbitalTest D γ f)) ν) ∧
        orbitalIntegral a O.quotient (orbitalTest D γ f) =
          orbitalIntegral b ν (orbitalTest D γ f) := by
    subst b
    let b' := twistedConj θ x a
    have hclosed : IsClosed (H b' : Set G₁) := by
      change IsClosed {g : G₁ | g⁻¹ * b' * g = b'}
      exact isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
    letI : LocallyCompactSpace (H b') := hclosed.locallyCompactSpace
    letI : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
    letI : SecondCountableTopology (H (twistedConj θ x a)) :=
      TopologicalSpace.Subtype.secondCountableTopology (H (twistedConj θ x a) : Set G₁)
    let φ := twistedCentralizerConj θ x a
    let ψ := twistedQuotientConj θ x a
    let e := unitsConjAlgEquiv (pointMatrixUnit D C x.val)
    have hlie : (V γ).map e.toLinearMap = V δ := by
      rw [hx]
      exact map_skewCommutant_pointMatrices_conj D C x.val γ
    have hmat (g : H a) :
        pointMatrices D C (φ g).val.val = e (pointMatrices D C g.val.val) :=
      pointMatrices_conj D C x.val g.val.val
    have hpres (X Y : M) : B (e X) (e Y) = B X Y := by
      simpa only [e, unitsConjAlgEquiv_apply, inv_inv] using
        productMatrixTraceForm_units_conj (pointMatrixUnit D C x.val)⁻¹ X Y
    letI : IsHaarMeasure (O.centralizer.map φ) := φ.isHaarMeasure_map O.centralizer
    have hηmap : HasTraceDensity (O.centralizer.map φ)
        (fun g => pointMatrices D C g.val.val) (V δ) c :=
      HasTraceDensity.map_of_algEquiv φ.toHomeomorph e hlie hmat hpres O.normalizedDensity
    have heq : η = O.centralizer.map φ := eq_of_hasTraceDensity hB hc hη hηmap
    have hνmap : IsCompatible (H b') μ η (O.quotient.map ψ) := by
      subst heq
      exact isCompatible_twistedQuotientConj_borel θ x a O.centralizer μ O.quotient O.compatible
    have hq : O.quotient.map ψ = ν := IsCompatible.unique hclosed hνmap hν
    rw [← hq]
    refine ⟨?_, (twistedOrbitalIntegral_twistedQuotientConj θ x a O.quotient
      (orbitalTest D γ f)).symm⟩
    let F := orbitalTest D γ f
    have heq : twistedOrbitFunction θ b' F ∘ ψ = twistedOrbitFunction θ a F := by
      funext y
      induction y using Quotient.inductionOn with
      | h g =>
        change twistedOrbitFunction θ b' F (twistedQuotientConj θ x a (Quotient.mk _ g)) =
          twistedOrbitFunction θ a F (Quotient.mk _ g)
        show F ((x⁻¹ * g)⁻¹ * (x⁻¹ * a * x) * (x⁻¹ * g)) = F (g⁻¹ * a * g)
        congr 1
        group
    change Integrable (twistedOrbitFunction θ a F) O.quotient ↔
      Integrable (twistedOrbitFunction θ b' F) (O.quotient.map ψ)
    rw [← heq]
    exact (integrable_map_equiv ψ.toMeasurableEquiv (twistedOrbitFunction θ b' F)).symm
  letI : IsHaarMeasure O'.centralizer := O'.haar
  letI : IsMulRightInvariant O'.centralizer := O'.rightInvariant
  rw [htest]
  exact hcompare (normalized σ δ) hnormalize O'.centralizer O'.quotient
    O'.normalizedDensity O'.compatible

end Langlands.Shimura.KottwitzReal
