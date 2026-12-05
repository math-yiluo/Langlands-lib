import Langlands.BaseChange.CyclicInductionLeviMatching
import Langlands.BaseChange.InducedKappaIntertwinerNonzero
import Langlands.BaseChange.KappaVanDijkStatement
import Langlands.BaseChange.CyclicInductionLeviLiftStatement
import Langlands.BaseChange.TwistedVanDijk.Proof
import Langlands.BaseChange.InducedCharacterFormulaFromTwisted

/-!
# Reduction: `κ`-lifts and normalized parabolic induction

`cyclicInductionInducedLiftReduction` proves `CyclicInductionInducedLiftReductionStatement`: the
`κ`-twisted van Dijk formula (`KappaVanDijkStatement`), the Haar change of variables along the
commutator map of a block unipotent radical (`RadicalConjugationPushforwardStatement`, over `F`
and over `E`), the comparison of transfer factors on a block Levi subgroup
(`CyclicInductionLeviTransferFactorStatement`) and the `κ`-lift on a block Levi subgroup
(`CyclicInductionLeviLiftStatement`) imply `CyclicInductionInducedLiftStatement`. See the paired
Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory GeneralLinear HarmonicAnalysis JacquetLanglands TraceFormula
open QuotientIntegration TwistedVanDijk
open scoped NNReal ENNReal

universe u v uV uW

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The four inputs imply the `κ`-lift of normalized parabolic inductions. -/
def CyclicInductionInducedLiftReductionStatement : Prop :=
  KappaVanDijkStatement.{u, uV} → RadicalConjugationPushforwardStatement.{u} →
    RadicalConjugationPushforwardStatement.{v} → CyclicInductionLeviTransferFactorStatement.{u, v} →
    CyclicInductionLeviLiftStatement.{u, v, uV, uW} → CyclicInductionInducedLiftStatement.{u, v, uV, uW}

section Normalize

variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ}
  [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

/-- A Haar measure on `GL_n(E)` is `μ(K)` times the Haar measure giving `K = GL_n(𝒪_E)` volume
one. -/
theorem exists_eq_smul_normalized (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure] :
    ∃ μ₀ : Measure (GeneralLinear n E), μ₀.IsHaarMeasure ∧ μ₀ (integralGL E n) = 1 ∧
      μ = (μ (integralGL E n)).toNNReal • μ₀ := by
  let C : TopologicalSpace.PositiveCompacts (GeneralLinear n E) :=
    ⟨⟨integralGL E n, isCompact_integralGL n⟩, by
      rw [(isOpen_integralGL (E := E) n).interior_eq]
      exact ⟨1, (integralGL E n).one_mem⟩⟩
  refine ⟨Measure.haarMeasure C, Measure.isHaarMeasure_haarMeasure C,
    Measure.haarMeasure_self, ?_⟩
  have hK : μ (integralGL E n) ≠ ⊤ := (isCompact_integralGL (E := E) n).measure_lt_top.ne
  rw [← Measure.coe_nnreal_smul, ENNReal.coe_toNNReal hK]
  exact Measure.haarMeasure_unique μ C

end Normalize

set_option maxHeartbeats 4000000 in
/-- **Reduction of `CyclicInductionInducedLiftStatement` to the four inputs.** -/
theorem cyclicInductionInducedLiftReduction :
    CyclicInductionInducedLiftReductionStatement.{u, v, uV, uW} := by
  intro hVD hRPu hRPv hTF hLL F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m hcyc hm κ hκ hker b e₀ he₀
    hpar₀ B e he hpar h hh W _ _ τ hτ V _ _ π hπ A c hτirr hπirr hlift
  have hA : ∀ a, IsKappaIntertwiner κ (π a) (A a) := fun a => (hlift a).2.1
  refine ⟨?_, ⟨inducedKappaIntertwiner_ne_zero (scaledBlockShape B d hcyc.pos) κ hκ π hπ A hA,
    inducedKappaIntertwiner_comp (scaledBlockShape B d hcyc.pos) κ hκ π A hA⟩, ?_⟩
  · refine mul_ne_zero (inv_ne_zero (Circle.coe_ne_zero _)) ?_
    exact Finset.prod_ne_zero_iff.mpr fun a _ => (hlift a).1
  · let _ : MeasurableSpace (GeneralLinear (m * d) F) := borel _
    have _ : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
    let _ : MeasurableSpace (GeneralLinear m E) := borel _
    have _ : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
    intro μG hμG μH hμH φ f hφ hf hmatch
    have := LocalFieldTopology.generalLinear_t2Space F (m * d)
    have := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
    have := LocalFieldTopology.generalLinear_t2Space E m
    have := LocalFieldTopology.generalLinear_locallyCompactSpace E m
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
    let _ : MeasurableSpace ((scaledBlockShape B d hcyc.pos).Levi F) := borel _
    have _ : BorelSpace ((scaledBlockShape B d hcyc.pos).Levi F) := ⟨rfl⟩
    let _ : MeasurableSpace (B.Levi E) := borel _
    have _ : BorelSpace (B.Levi E) := ⟨rfl⟩
    have : ∀ a, T2Space (GeneralLinear (B.size a * d) F) := fun a =>
      LocalFieldTopology.generalLinear_t2Space F (B.size a * d)
    have : ∀ a, LocallyCompactSpace (GeneralLinear (B.size a * d) F) := fun a =>
      LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size a * d)
    have : ∀ a, TotallyDisconnectedSpace (GeneralLinear (B.size a * d) F) := fun a =>
      LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (B.size a * d)
    have : ∀ a, T2Space (GeneralLinear (B.size a) E) := fun a =>
      LocalFieldTopology.generalLinear_t2Space E (B.size a)
    have : ∀ a, LocallyCompactSpace (GeneralLinear (B.size a) E) := fun a =>
      LocalFieldTopology.generalLinear_locallyCompactSpace E (B.size a)
    have : ∀ a, TotallyDisconnectedSpace (GeneralLinear (B.size a) E) := fun a =>
      LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (B.size a)
    obtain ⟨μG₀, hμG₀, hμG₀K, hμGeq⟩ := exists_eq_smul_normalized μG
    obtain ⟨μH₀, hμH₀, hμH₀K, hμHeq⟩ := exists_eq_smul_normalized μH
    generalize (μG (integralGL F (m * d))).toNNReal = sG at hμGeq
    generalize (μH (integralGL E m)).toNNReal = sH at hμHeq
    subst hμGeq hμHeq
    set ψ := kappaParabolicConstantTerm F (scaledBlockShape B d hcyc.pos) κ hκ φ with hψ
    set fP := kappaParabolicConstantTerm E B 1 (continuous_one_circle Eˣ) f with hfP
    set κε : ℂ := ((κ (h * inductionBlockSign F B d) : Circle) : ℂ) with hκε
    -- the `κ`-twisted van Dijk formula on `G`
    have hVDφ := hVD F (m * d) (scaledBlockShape B d hcyc.pos) V π hπ κ hκ A hA μG₀
      (orbitalDescentLeviHaar F (scaledBlockShape B d hcyc.pos))
      (orbitalDescentRadicalHaar (E := F) (scaledBlockShape B d hcyc.pos))
      (standardCompactHaar F (m * d)) hμG₀K
      (orbitalDescentLeviHaar_integral F (scaledBlockShape B d hcyc.pos))
      (orbitalDescentRadicalHaar_integral (scaledBlockShape B d hcyc.pos)) φ ψ
      (fun x => kappaParabolicConstantTerm_apply_unipotentSubgroup
        (scaledBlockShape B d hcyc.pos) κ hκ _
        (orbitalDescentRadicalHaar_integral (scaledBlockShape B d hcyc.pos))
        (standardCompactHaar F (m * d)) φ x)
    -- the van Dijk formula on `H`
    have hVDH := TwistedVanDijk.twistedVanDijk E E (1 : E ≃ₐ[E] E) m B W τ hτ
      (fun a => oneSigmaIntertwiner (B.size a) (τ a)) μH₀ (orbitalDescentLeviHaar E B)
      (orbitalDescentRadicalHaar (E := E) B) (standardCompactHaar E m) hμH₀K
      (orbitalDescentLeviHaar_integral E B) (orbitalDescentRadicalHaar_integral B) f fP
      (fun x => by
        rw [kappaParabolicConstantTerm_apply_unipotentSubgroup B 1 (continuous_one_circle Eˣ) _
          (orbitalDescentRadicalHaar_integral B) (standardCompactHaar E m) f x]
        simp only [MonoidHom.one_apply, Circle.coe_one, mul_one, entrywiseAut_one_apply])
    rw [inducedSigmaIntertwiner_one_toLinearMap, leviTensorIntertwiner_one_toLinearMap,
      twistedDistribution_one, twistedDistribution_one] at hVDH
    -- the scalars
    have hsG : ((sG • μG₀).real (integralGL F (m * d)) : ℂ) = (sG : ℂ) := by
      simp [Measure.real, hμG₀K]
    have hsH : ((sH • μH₀).real (integralGL E m) : ℂ) = (sH : ℂ) := by
      simp [Measure.real, hμH₀K]
    -- the `κ`-lift on the Levi subgroup
    have hLLapp := hLL F E σ₀ d m hcyc κ hκ hker b B e he hpar W τ hτ V π hπ A c hlift
      (orbitalDescentLeviHaar F (scaledBlockShape B d hcyc.pos)) (orbitalDescentLeviHaar E B)
      (((sG : ℂ) * κε) • ψ) ((sH : ℂ) • fP)
      (fun x hx a => by
        have hψx : ψ x ≠ 0 := fun h0 => hx (by simp [h0])
        exact isRegularSemisimple_block (hm := isRegularSemisimple_of_kappaParabolicConstantTerm_ne_zero
          (scaledBlockShape B d hcyc.pos) κ hκ φ hφ x hψx) (i := a))
      (fun γ hγ a => by
        have hfγ : fP γ ≠ 0 := fun h0 => hγ (by simp [h0])
        have h1 := isRegularSemisimple_restriction_of_kappaParabolicConstantTerm_ne_zero hcyc b B
          1 (continuous_one_circle Eˣ) f hf γ hfγ
        rw [restrictionEmbedding_leviEmbedding_scaled b B hcyc.pos γ] at h1
        exact isRegularSemisimple_block (hm := h1) (i := a))
      (fun γ _ => by
        have hB := leviKappaMatchAt_constantTerm hRPu hRPv hTF σ₀ d m hcyc κ hκ hker b B e he hpar
          h e₀ hh (sG • μG₀) (sH • μH₀) φ f hφ hf hmatch γ
        rw [hsG, hsH] at hB
        exact hB)
    rw [LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul] at hLLapp
    have hL := twistedDistribution_smul_measure μG₀
      ((LocalFieldData.ofInstances F).normalizedProductInduced (scaledBlockShape B d hcyc.pos) π)
      (isAdmissible_normalizedProductInduced (scaledBlockShape B d hcyc.pos) π hπ) sG
      (inducedKappaIntertwiner (scaledBlockShape B d hcyc.pos) κ hκ π A hA) φ
    have hR := distribution_smul_measure μH₀
      ((LocalFieldData.ofInstances E).normalizedProductInduced B τ)
      (isAdmissible_normalizedProductInduced B τ hτ) sH f
    refine ((hL.trans (congrArg (fun z => (sG : ℂ) * z) hVDφ)).trans ?_).trans
      (congrArg (fun z => (κε⁻¹ * ∏ a, c a) * z)
        (hR.trans (congrArg (fun z => (sH : ℂ) * z) hVDH))).symm
    have hκε0 : κε ≠ 0 := Circle.coe_ne_zero _
    have hinv : κε⁻¹ * κε = 1 := inv_mul_cancel₀ hκε0
    linear_combination κε⁻¹ * hLLapp - ((sG : ℂ) * twistedDistribution
      (orbitalDescentLeviHaar F (scaledBlockShape B d hcyc.pos))
      ((scaledBlockShape B d hcyc.pos).blockTensor π) (FiniteTensor.isAdmissible_external π hπ)
      (leviTensorOperator (scaledBlockShape B d hcyc.pos) A) ψ) * hinv

end Langlands.BaseChange
