import Langlands.BaseChange.CyclicInductionInducedLiftSupport
import Langlands.BaseChange.CyclicInductionLeviTransferFactorStatement
import Langlands.BaseChange.RadicalConjugationPushforwardStatement
import Langlands.BaseChange.CyclicInductionCentralizer
import Langlands.BaseChange.GeneralLinearLeviDiscriminant
import Langlands.BaseChange.TraceDistributionHaarScaling
import Langlands.BaseChange.TwistedLocalDescent.LocalHelpers
import Langlands.BaseChange.TwistedLocalDescent.DiscriminantWeight
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.TraceFormula.RigidOrbitalIntegral

/-!
# Matching of constant terms on the block Levi subgroups

If `φ` on `GL_{md}(F)` and `f` on `GL_m(E)` have matching orbital integrals for the transfer
factor defined by `e₀ = h e₁ ⋯ e_r`, their constant terms along the block parabolic subgroups,
scaled by the volumes of the maximal compact subgroups and by `κ(h ε)`, have matching orbital
integrals on the block Levi subgroups (`LeviKappaMatchAt`) for the product of the block transfer
factors. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory GeneralLinear HarmonicAnalysis JacquetLanglands TraceFormula
open QuotientIntegration TwistedVanDijk
open scoped NNReal

universe u v

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section ConstSMul

variable {G : Type u} [Group G]

/-- Scaling the function scales the weighted orbital integral. -/
theorem weightedOrbitalIntegral_const_smul (ω : G →* Circle) (δ : G)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, ω c = 1)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))) (c : ℂ) (f : G → ℂ) :
    weightedOrbitalIntegral ω δ hω ν (c • f) = c * weightedOrbitalIntegral ω δ hω ν f := by
  unfold weightedOrbitalIntegral
  rw [← integral_const_mul]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    rw [weightedOrbitFunction_mk, weightedOrbitFunction_mk, Pi.smul_apply, smul_eq_mul]
    ring

end ConstSMul

section Matching

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

/-- The trivial character is continuous. -/
theorem continuous_one_circle (K : Type*) [Monoid K] [TopologicalSpace K] :
    Continuous (1 : K →* Circle) :=
  continuous_const

set_option maxHeartbeats 2000000 in
/-- **Matching of the constant terms on the block Levi subgroups.** -/
theorem leviKappaMatchAt_constantTerm
    (hRPu : RadicalConjugationPushforwardStatement.{u})
    (hRPv : RadicalConjugationPushforwardStatement.{v})
    (hTF : CyclicInductionLeviTransferFactorStatement.{u, v})
    (σ₀ : E ≃ₐ[F] E) (d m : ℕ) (hcyc : IsCyclicAlgebra σ₀ d)
    (κ : Fˣ →* Circle) (hκ : Continuous κ) (hker : κ.ker = LocalClassField.normSubgroup F E)
    (b : Module.Basis (Fin d) F E) (B : BlockShape m) (e : Fin B.length → E)
    (he : ∀ a, e a ≠ 0) (hpar : ∀ a, σ₀ (e a) = (-1) ^ (B.size a * (d - 1)) * e a)
    (h : Fˣ) (e₀ : E) (hh : algebraMap F E (h : F) * ∏ a, e a = e₀)
    [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    [MeasurableSpace ((scaledBlockShape B d hcyc.pos).Levi F)]
    [BorelSpace ((scaledBlockShape B d hcyc.pos).Levi F)]
    [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)]
    (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
    (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
    (φ : SchwartzBruhat (GeneralLinear (m * d) F)) (f : SchwartzBruhat (GeneralLinear m E))
    (hφ : IsRegularSupported (φ : GeneralLinear (m * d) F → ℂ))
    (hf : ∀ g : GeneralLinear m E, f g ≠ 0 → IsRegularSemisimple (restrictionEmbedding b m g))
    (hmatch : AreKappaMatching b κ σ₀ e₀ μG μH φ f) (γ : B.Levi E) :
    LeviKappaMatchAt b κ σ₀ B hcyc.pos e
      (orbitalDescentLeviHaar F (scaledBlockShape B d hcyc.pos)) (orbitalDescentLeviHaar E B)
      (((μG.real (integralGL F (m * d)) : ℂ) * ((κ (h * inductionBlockSign F B d) : Circle) : ℂ)) •
        ⇑(kappaParabolicConstantTerm F (scaledBlockShape B d hcyc.pos) κ hκ φ))
      (((μH.real (integralGL E m) : ℂ)) •
        ⇑(kappaParabolicConstantTerm E B 1 (continuous_one_circle Eˣ) f)) γ := by
  set x := leviRestriction b B hcyc.pos γ with hx
  set ψ := kappaParabolicConstantTerm F (scaledBlockShape B d hcyc.pos) κ hκ φ with hψ
  set fP := kappaParabolicConstantTerm E B 1 (continuous_one_circle Eˣ) f with hfP
  set sG : ℂ := (μG.real (integralGL F (m * d)) : ℂ) with hsG
  set tH : ℂ := (μH.real (integralGL E m) : ℂ) with htH
  set κε : ℂ := ((κ (h * inductionBlockSign F B d) : Circle) : ℂ) with hκε
  have hL2 : restrictionEmbedding b m (B.leviEmbedding E γ) = (scaledBlockShape B d hcyc.pos).leviEmbedding F x :=
    restrictionEmbedding_leviEmbedding_scaled b B hcyc.pos γ
  intro μTH' _ _ μTG' _ _ νH' νG' hνH' hνG' hmapL
  by_cases hreg : IsRegularSemisimple ((scaledBlockShape B d hcyc.pos).leviEmbedding F x)
  swap
  · -- Not regular in `G`: both orbital integrals vanish.
    have hG0 : ∀ y : (scaledBlockShape B d hcyc.pos).Levi F, ((sG * κε) • ⇑ψ) (y⁻¹ * x * y) = 0 := by
      intro y
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hy : ψ (y⁻¹ * x * y) = 0
      · rw [hy, mul_zero]
      · exfalso
        apply hreg
        have h1 := isRegularSemisimple_of_kappaParabolicConstantTerm_ne_zero (scaledBlockShape B d hcyc.pos) κ hκ φ hφ _ hy
        unfold IsRegularSemisimple at h1 ⊢
        rwa [map_mul, map_mul, map_inv, charpoly_conj] at h1
    have hH0 : ∀ y : B.Levi E, (tH • ⇑fP) (y⁻¹ * γ * y) = 0 := by
      intro y
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hy : fP (y⁻¹ * γ * y) = 0
      · rw [hy, mul_zero]
      · exfalso
        apply hreg
        have h1 := isRegularSemisimple_restriction_of_kappaParabolicConstantTerm_ne_zero hcyc b B
          1 (continuous_one_circle Eˣ) f hf _ hy
        rw [← hL2]
        unfold IsRegularSemisimple at h1 ⊢
        rw [restrictionEmbedding_val] at h1 ⊢
        rwa [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul,
          charpoly_restrictionMatrixAlgHom_congr hcyc b
            (A' := ((B.leviEmbedding E γ : GeneralLinear m E) : Matrix (Fin m) (Fin m) E))
            (by rw [← Units.val_mul, ← Units.val_mul, charpoly_conj])] at h1
    rw [TraceFormula.orbitalIntegral_eq_zero_of_forall _ _ hH0 _]
    unfold leviKappaOrbitalIntegral
    split_ifs with hω
    · rw [TraceFormula.weightedOrbitalIntegral_eq_zero_of_forall _ _ _ _ hG0 _, mul_zero]
    · rw [mul_zero]
  · -- Regular in `G`.
    have hreg' : IsRegularSemisimple (restrictionEmbedding b m (B.leviEmbedding E γ)) := by
      rw [hL2]; exact hreg
    have hγH : IsRegularSemisimple (B.leviEmbedding E γ) :=
      isRegularSemisimple_of_restrictionEmbedding hcyc b hreg'
    have hCG := glCentralizer_le_leviSubgroup_of_isRegularSemisimple (scaledBlockShape B d hcyc.pos) x hreg
    have hCH := glCentralizer_le_leviSubgroup_of_isRegularSemisimple B γ hγH
    set eG := leviCentralizerEquiv (scaledBlockShape B d hcyc.pos) x hCG with heG
    set eH := leviCentralizerEquiv B γ hCH with heH
    let μTG : Measure (glCentralizer ((scaledBlockShape B d hcyc.pos).leviEmbedding F x)) := μTG'.map eG
    let μTH : Measure (glCentralizer (B.leviEmbedding E γ)) := μTH'.map eH
    have : μTG.IsHaarMeasure := eG.isHaarMeasure_map μTG'
    have : μTG.IsMulRightInvariant := isMulRightInvariant_map eG μTG'
    have : μTH.IsHaarMeasure := eH.isHaarMeasure_map μTH'
    have : μTH.IsMulRightInvariant := isMulRightInvariant_map eH μTH'
    have : μG.IsMulRightInvariant := TwistedLocalDescent.isMulRightInvariant_generalLinear μG
    have : μH.IsMulRightInvariant := TwistedLocalDescent.isMulRightInvariant_generalLinear μH
    have : μG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    have : μH.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    have hclG := isClosed_twistedCentralizer (MonoidHom.id (GeneralLinear (m * d) F))
      continuous_id ((scaledBlockShape B d hcyc.pos).leviEmbedding F x)
    have hclH := isClosed_twistedCentralizer (MonoidHom.id (GeneralLinear m E))
      continuous_id (B.leviEmbedding E γ)
    have : LocallyCompactSpace (glCentralizer ((scaledBlockShape B d hcyc.pos).leviEmbedding F x)) := hclG.locallyCompactSpace
    have : LocallyCompactSpace (glCentralizer (B.leviEmbedding E γ)) := hclH.locallyCompactSpace
    have : TopologicalSpace.PseudoMetrizableSpace (glCentralizer ((scaledBlockShape B d hcyc.pos).leviEmbedding F x)) :=
      hclG.isClosedEmbedding_subtypeVal.isEmbedding.isInducing.pseudoMetrizableSpace
    have : TopologicalSpace.PseudoMetrizableSpace (glCentralizer (B.leviEmbedding E γ)) :=
      hclH.isClosedEmbedding_subtypeVal.isEmbedding.isInducing.pseudoMetrizableSpace
    have : μTG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    have : μTH.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    obtain ⟨νG, hνG⟩ := compatibleMeasureExists _ hclG μG μTG
    obtain ⟨νH, hνH⟩ := compatibleMeasureExists _ hclH μH μTH
    -- the measures on the two centralizers correspond
    have hcι : Continuous (restrictionEmbedding b m) :=
      (isClosedEmbedding_restrictionEmbedding b).continuous
    have hcR : Continuous (leviRestriction b B hcyc.pos) :=
      continuous_pi fun a => (isClosedEmbedding_restrictionEmbedding (m := B.size a) b).continuous.comp
        (continuous_apply a)
    have hmeas : Measure.map (fun t : glCentralizer (B.leviEmbedding E γ) =>
        restrictionEmbedding b m (t : GeneralLinear m E)) μTH =
        Measure.map (fun t : glCentralizer ((scaledBlockShape B d hcyc.pos).leviEmbedding F x) =>
          (t : GeneralLinear (m * d) F)) μTG := by
      show Measure.map (fun t : glCentralizer (B.leviEmbedding E γ) =>
          restrictionEmbedding b m (t : GeneralLinear m E)) (μTH'.map eH) =
        Measure.map (fun t : glCentralizer ((scaledBlockShape B d hcyc.pos).leviEmbedding F x) =>
          (t : GeneralLinear (m * d) F)) (μTG'.map eG)
      rw [Measure.map_map (g := fun t : glCentralizer (B.leviEmbedding E γ) =>
          restrictionEmbedding b m (t : GeneralLinear m E))
          (f := ⇑eH) (hcι.comp continuous_subtype_val).measurable eH.continuous.measurable,
        Measure.map_map (g := fun t : glCentralizer ((scaledBlockShape B d hcyc.pos).leviEmbedding F x) =>
          (t : GeneralLinear (m * d) F)) (f := ⇑eG) continuous_subtype_val.measurable
          eG.continuous.measurable]
      have h1 : (fun t : glCentralizer (B.leviEmbedding E γ) =>
          restrictionEmbedding b m (t : GeneralLinear m E)) ∘ eH =
          ((scaledBlockShape B d hcyc.pos).leviEmbedding F) ∘ (fun t : twistedCentralizer (MonoidHom.id (B.Levi E)) γ =>
            leviRestriction b B hcyc.pos (t : B.Levi E)) := by
        funext t
        exact restrictionEmbedding_leviEmbedding_scaled b B hcyc.pos t.val
      have h2 : (fun t : glCentralizer ((scaledBlockShape B d hcyc.pos).leviEmbedding F x) =>
          (t : GeneralLinear (m * d) F)) ∘ eG =
          ((scaledBlockShape B d hcyc.pos).leviEmbedding F) ∘ (fun t : twistedCentralizer (MonoidHom.id ((scaledBlockShape B d hcyc.pos).Levi F)) x =>
            (t : (scaledBlockShape B d hcyc.pos).Levi F)) := by
        funext t
        rfl
      have hLm : Measurable ⇑((scaledBlockShape B d hcyc.pos).leviEmbedding F) :=
        ((scaledBlockShape B d hcyc.pos).leviEmbeddingContinuous F).continuous.measurable
      rw [h1, h2, ← Measure.map_map (g := ⇑((scaledBlockShape B d hcyc.pos).leviEmbedding F))
          (f := fun t : twistedCentralizer (MonoidHom.id (B.Levi E)) γ =>
            leviRestriction b B hcyc.pos (t : B.Levi E)) hLm
          (hcR.comp continuous_subtype_val).measurable,
        ← Measure.map_map (g := ⇑((scaledBlockShape B d hcyc.pos).leviEmbedding F))
          (f := fun t : twistedCentralizer (MonoidHom.id ((scaledBlockShape B d hcyc.pos).Levi F))
            x => (t : (scaledBlockShape B d hcyc.pos).Levi F)) hLm
          continuous_subtype_val.measurable, hmapL]
    -- the matching of `φ` and `f` at `γ`
    have hm := hmatch (B.leviEmbedding E γ) hreg'
    have hm' : ∀ P : GeneralLinear (m * d) F, restrictionEmbedding b m (B.leviEmbedding E γ) = P →
        ∀ (μTG : Measure (glCentralizer P)) [μTG.IsHaarMeasure] [μTG.IsMulRightInvariant]
          (νG : Measure (LeftQuotient (glCentralizer P))),
        IsCompatible (glCentralizer P) μG μTG νG →
        Measure.map (fun t : glCentralizer (B.leviEmbedding E γ) =>
          restrictionEmbedding b m (t : GeneralLinear m E)) μTH =
          Measure.map (fun t : glCentralizer P => (t : GeneralLinear (m * d) F)) μTG →
        inductionTransferFactor b κ σ₀ e₀ (B.leviEmbedding E γ) *
            kappaOrbitalIntegral κ P νG φ = orbitalIntegral (B.leviEmbedding E γ) νH f := by
      intro P hP
      subst hP
      intro μTG _ _ νG hνG hmeas
      exact hm μTH μTG νH νG hνH hνG hmeas
    have hmt := hm' _ hL2 μTG νG hνG hmeas
    have hω : ∀ c ∈ twistedCentralizer (MonoidHom.id (GeneralLinear (m * d) F))
        ((scaledBlockShape B d hcyc.pos).leviEmbedding F x), (κ.comp determinant) c = 1 := by
      intro c hc
      rw [← hL2] at hc
      exact kappa_det_eq_one_of_mem_centralizer_restrictionEmbedding b κ hker
        (B.leviEmbedding E γ) hreg' hc
    rw [kappaOrbitalIntegral] at hmt
    split_ifs at hmt with hωc
    swap
    · exact absurd hω hωc
    have hωM : ∀ c ∈ twistedCentralizer (MonoidHom.id ((scaledBlockShape B d hcyc.pos).Levi F)) x,
        leviKappaCharacter κ (scaledBlockShape B d hcyc.pos) c = 1 := fun c hc => hω _ (eG ⟨c, hc⟩).property
    -- descent on `G`
    have hDG : relativeParabolicDiscriminant (scaledBlockShape B d hcyc.pos) F x ≠ 0 := relativeParabolicDiscriminant_ne_zero (scaledBlockShape B d hcyc.pos) hreg
    set cG : ℝ≥0 := (NNReal.sqrt (residueAbsoluteNNReal F (relativeParabolicDiscriminant (scaledBlockShape B d hcyc.pos) F x)))⁻¹
      with hcG
    have hpushG : ∀ a : (scaledBlockShape B d hcyc.pos).Levi F,
        (orbitalDescentRadicalHaar (E := F) (scaledBlockShape B d hcyc.pos)).map
            (twistedRadicalFibre (1 : F ≃ₐ[F] F) (scaledBlockShape B d hcyc.pos) (a⁻¹ * x * a)) =
          (cG * NNReal.sqrt ((LocalFieldData.ofInstances F).leviModulus (scaledBlockShape B d hcyc.pos) (a⁻¹ * x * a) : ℝ≥0)) •
            orbitalDescentRadicalHaar (E := F) (scaledBlockShape B d hcyc.pos) := by
      intro a
      have hconj : relativeParabolicDiscriminant (scaledBlockShape B d hcyc.pos) F (a⁻¹ * x * a) =
          relativeParabolicDiscriminant (scaledBlockShape B d hcyc.pos) F x := by
        have := relativeParabolicDiscriminant_conj (scaledBlockShape B d hcyc.pos) F a⁻¹ x
        rwa [inv_inv] at this
      rw [hRPu F (m * d) (scaledBlockShape B d hcyc.pos) (orbitalDescentRadicalHaar (E := F) (scaledBlockShape B d hcyc.pos)) (a⁻¹ * x * a)
        (by rw [hconj]; exact hDG), hconj]
    have hdescG := weightedOrbitalIntegral_eq_kappaConstantTerm_of_radicalPushforward (E := F) (scaledBlockShape B d hcyc.pos)
      κ hκ x hreg hCG hω hωM μG μTG νG hνG μTG' rfl νG' hνG' cG hpushG φ
    -- descent on `H`
    have hω1 : ∀ c ∈ twistedCentralizer (MonoidHom.id (GeneralLinear m E)) (B.leviEmbedding E γ),
        ((1 : Eˣ →* Circle).comp determinant) c = 1 := fun _ _ => rfl
    have hω1M : ∀ c ∈ twistedCentralizer (MonoidHom.id (B.Levi E)) γ,
        leviKappaCharacter (1 : Eˣ →* Circle) B c = 1 := fun _ _ => rfl
    have hDH : relativeParabolicDiscriminant B E γ ≠ 0 := relativeParabolicDiscriminant_ne_zero B hγH
    set cH : ℝ≥0 := (NNReal.sqrt (residueAbsoluteNNReal E (relativeParabolicDiscriminant B E γ)))⁻¹
      with hcH
    have hpushH : ∀ a : B.Levi E,
        (orbitalDescentRadicalHaar (E := E) B).map
            (twistedRadicalFibre (1 : E ≃ₐ[E] E) B (a⁻¹ * γ * a)) =
          (cH * NNReal.sqrt ((LocalFieldData.ofInstances E).leviModulus B (a⁻¹ * γ * a) : ℝ≥0)) •
            orbitalDescentRadicalHaar (E := E) B := by
      intro a
      have hconj : relativeParabolicDiscriminant B E (a⁻¹ * γ * a) =
          relativeParabolicDiscriminant B E γ := by
        have := relativeParabolicDiscriminant_conj B E a⁻¹ γ
        rwa [inv_inv] at this
      rw [hRPv E m B (orbitalDescentRadicalHaar (E := E) B) (a⁻¹ * γ * a)
        (by rw [hconj]; exact hDH), hconj]
    have hdescH := weightedOrbitalIntegral_eq_kappaConstantTerm_of_radicalPushforward (E := E) B
      1 (continuous_one_circle Eˣ) γ hγH hCH hω1 hω1M μH μTH νH hνH μTH' rfl νH' hνH' cH hpushH f
    rw [weightedOrbitalIntegral_eq_orbitalIntegral _ (fun _ => rfl),
      weightedOrbitalIntegral_eq_orbitalIntegral _ (fun _ => rfl)] at hdescH
    -- the transfer factor
    have hTFγ := hTF F E σ₀ d m hcyc κ hker b B e he hpar h e₀ hh γ hreg'
    set P : ℂ := ∏ a, inductionTransferFactor b κ σ₀ (e a) (γ a) with hP
    set Δ₀ : ℂ := inductionTransferFactor b κ σ₀ e₀ (B.leviEmbedding E γ) with hΔ₀
    set rG : ℝ := Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
      (relativeParabolicDiscriminant (scaledBlockShape B d hcyc.pos) F x)) with hrG
    set rH : ℝ := Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
      (Algebra.norm F (relativeParabolicDiscriminant B E γ))) with hrH
    have E2 : Δ₀ * (rH : ℂ) = κε * P * (rG : ℂ) := hTFγ
    have hrG0 : 0 < rG := Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos hDG)
    have hrH0 : 0 < rH := Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos
      ((Algebra.norm_ne_zero_iff).mpr hDH))
    have hGc : (rG : ℂ) * (cG : ℂ) = 1 := by
      have : (cG : ℝ) = rG⁻¹ := by
        rw [hcG, NNReal.coe_inv, Real.coe_sqrt]
        rfl
      rw [show (cG : ℂ) = ((cG : ℝ) : ℂ) from rfl, this, Complex.ofReal_inv]
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hrG0.ne')
    have hHc : (rH : ℂ) * (cH : ℂ) = 1 := by
      have : (cH : ℝ) = rH⁻¹ := by
        rw [hcH, NNReal.coe_inv, Real.coe_sqrt, hrH,
          TwistedLocalDescent.residueNormalizedAbsoluteValue_norm]
        rfl
      rw [show (cH : ℂ) = ((cH : ℝ) : ℂ) from rfl, this, Complex.ofReal_inv]
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hrH0.ne')
    set WG := weightedOrbitalIntegral (leviKappaCharacter κ (scaledBlockShape B d hcyc.pos)) x hωM νG' ⇑ψ with hWG
    set OH := orbitalIntegral γ νH' ⇑fP with hOH
    have E1 : Δ₀ * (sG * cG * WG) = tH * cH * OH := by
      rw [← hdescG, hmt, hdescH]
    unfold leviKappaOrbitalIntegral
    split_ifs with hωMc
    swap
    · exact absurd hωM hωMc
    rw [weightedOrbitalIntegral_const_smul]
    change P * ((sG * κε) * WG) = twistedOrbitalIntegral (MonoidHom.id (B.Levi E)) γ νH' (tH • ⇑fP)
    rw [twistedOrbitalIntegral_const_smul]
    change P * ((sG * κε) * WG) = tH * OH
    linear_combination (↑rH : ℂ) * E1 - (sG * ↑cG * WG) * E2 - (κε * P * sG * WG) * hGc +
      (tH * OH) * hHc

end Matching

end Langlands.BaseChange
