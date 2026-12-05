import Langlands.BaseChange.TwistedLocalDescent.ConstantTerm
import Langlands.BaseChange.CyclicInductionInducedIntertwiner

/-!
# The `κ`-weighted normalized parabolic constant term

For a nonarchimedean local field `E`, a block shape `B` of `n` and a continuous character
`κ : Eˣ → Circle`, this module constructs the complex-linear map from Schwartz–Bruhat functions
on `G = GL_n(E)` to Schwartz–Bruhat functions on the block Levi `M = B.Levi E`,

`φ ↦ (x ↦ δ_P(x)^{1/2} ∫_U ∫_K φ(k⁻¹ x u k) κ(det k) dk du)`,

with the Haar probability measure on `K = GL_n(𝒪_E)` and the Haar measure on the unipotent
radical `U` giving `U ∩ K` volume one. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology

namespace Langlands.BaseChange

open Langlands.HarmonicAnalysis Langlands.GeneralLinear ParabolicConstantTerm TwistedVanDijk

universe uE

section LocalField

variable (E : Type uE) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ} (B : BlockShape n) (κ : Eˣ →* Circle)
  (hκ : Continuous κ)

include hκ in
/-- The weight `(g, k) ↦ κ(det k)` on `G × K` is locally constant. -/
theorem isLocallyConstant_kappaCompactWeight :
    IsLocallyConstant fun p : GeneralLinear n E × standardMaximalCompact E n =>
      ((κ (determinant (p.2 : GeneralLinear n E)) : Circle) : ℂ) :=
  (isLocallyConstant_circleCharacter κ hκ).comp_continuous
    ((Matrix.GeneralLinearGroup.continuous_det (n := Fin n) (R := E)).comp
      (continuous_subtype_val.comp continuous_snd))

/-- The weighted kernel `(g, k) ↦ κ(det k) φ(k⁻¹ g k)` on `G × K`. -/
def kappaConjugationKernel (φ : SchwartzBruhat (GeneralLinear n E)) :
    SchwartzBruhat (GeneralLinear n E × standardMaximalCompact E n) :=
  haveI := LocalFieldTopology.t2Space E
  mulLocallyConstant (isLocallyConstant_kappaCompactWeight E κ hκ)
    (twistedConjugationKernel (standardMaximalCompact E n) id continuous_id φ)

@[simp] theorem kappaConjugationKernel_apply (φ : SchwartzBruhat (GeneralLinear n E))
    (g : GeneralLinear n E) (k : standardMaximalCompact E n) :
    kappaConjugationKernel E κ hκ φ (g, k) =
      ((κ (determinant (k : GeneralLinear n E)) : Circle) : ℂ) *
        φ ((k : GeneralLinear n E)⁻¹ * g * k) := by
  have := LocalFieldTopology.t2Space E
  simp [kappaConjugationKernel]

variable [MeasurableSpace (standardMaximalCompact E n)]
  [BorelSpace (standardMaximalCompact E n)]

include hκ in
/-- Integrability of the weighted compact fibre. -/
theorem integrable_kappaCompactFibre (μK : Measure (standardMaximalCompact E n))
    [IsFiniteMeasureOnCompacts μK] (φ : SchwartzBruhat (GeneralLinear n E))
    (g : GeneralLinear n E) :
    Integrable (fun k : standardMaximalCompact E n =>
      ((κ (determinant (k : GeneralLinear n E)) : Circle) : ℂ) *
        φ ((k : GeneralLinear n E)⁻¹ * g * k)) μK := by
  have := LocalFieldTopology.t2Space E
  have h := (SchwartzBruhat.sliceSnd (kappaConjugationKernel E κ hκ φ) g).integrable μK
  convert h using 1
  funext k
  simp

/-- The weighted compact average `g ↦ ∫_K κ(det k) φ(k⁻¹ g k) dk`. -/
def kappaCompactAverage (μK : Measure (standardMaximalCompact E n))
    [IsFiniteMeasureOnCompacts μK] :
    SchwartzBruhat (GeneralLinear n E) →ₗ[ℂ] SchwartzBruhat (GeneralLinear n E) where
  toFun φ :=
    haveI := LocalFieldTopology.t2Space E
    SchwartzBruhat.partialIntegral (kappaConjugationKernel E κ hκ φ) μK
  map_add' φ ψ := schwartzBruhat_ext fun g => by
    have := LocalFieldTopology.t2Space E
    change ∫ k, kappaConjugationKernel E κ hκ (φ + ψ) (g, k) ∂μK =
      ∫ k, kappaConjugationKernel E κ hκ φ (g, k) ∂μK +
        ∫ k, kappaConjugationKernel E κ hκ ψ (g, k) ∂μK
    simp only [kappaConjugationKernel_apply]
    rw [← integral_add (integrable_kappaCompactFibre E κ hκ μK φ g)
      (integrable_kappaCompactFibre E κ hκ μK ψ g)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    change _ * (φ _ + ψ _) = _ * φ _ + _ * ψ _
    ring
  map_smul' a φ := schwartzBruhat_ext fun g => by
    have := LocalFieldTopology.t2Space E
    change ∫ k, kappaConjugationKernel E κ hκ (a • φ) (g, k) ∂μK =
      a * ∫ k, kappaConjugationKernel E κ hκ φ (g, k) ∂μK
    simp only [kappaConjugationKernel_apply]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    change _ * (a * φ _) = a * (_ * φ _)
    ring

@[simp] theorem kappaCompactAverage_apply (μK : Measure (standardMaximalCompact E n))
    [IsFiniteMeasureOnCompacts μK] (φ : SchwartzBruhat (GeneralLinear n E))
    (g : GeneralLinear n E) :
    kappaCompactAverage E κ hκ μK φ g =
      ∫ k, ((κ (determinant (k : GeneralLinear n E)) : Circle) : ℂ) *
        φ ((k : GeneralLinear n E)⁻¹ * g * k) ∂μK := by
  have := LocalFieldTopology.t2Space E
  change ∫ k, kappaConjugationKernel E κ hκ φ (g, k) ∂μK = _
  simp only [kappaConjugationKernel_apply]

variable [MeasurableSpace (B.unipotentRadical E)] [BorelSpace (B.unipotentRadical E)]

/-- **The `κ`-weighted normalized parabolic constant term**
`φ ↦ (x ↦ δ_P(x)^{1/2} ∫_U ∫_K κ(det k) φ(k⁻¹ x u k) dk du)`, with the Haar probability on
`K = GL_n(𝒪_E)` and the Haar measure on `U` giving `U ∩ K` volume one. -/
def kappaParabolicConstantTerm :
    SchwartzBruhat (GeneralLinear n E) →ₗ[ℂ] SchwartzBruhat (B.Levi E) :=
  haveI := LocalFieldTopology.t2Space E
  mulLocallyConstant (isLocallyConstant_leviHalfModulus E B) ∘ₗ
    radicalIntegral B (standardRadicalHaar E B) ∘ₗ
      kappaCompactAverage E κ hκ (standardCompactHaar E n)

/-- **Evaluation** of the `κ`-weighted constant term with the standard measures. -/
theorem kappaParabolicConstantTerm_apply (φ : SchwartzBruhat (GeneralLinear n E))
    (x : B.Levi E) :
    kappaParabolicConstantTerm E B κ hκ φ x =
      ((LocalFieldData.ofInstances E).leviHalfModulus B x : ℂ) *
        ∫ u, ∫ k, ((κ (determinant (k : GeneralLinear n E)) : Circle) : ℂ) *
          φ ((k : GeneralLinear n E)⁻¹ * B.leviEmbedding E x *
            ((u : B.parabolic E) : GeneralLinear n E) * k)
          ∂(standardCompactHaar E n) ∂(standardRadicalHaar E B) := by
  have := LocalFieldTopology.t2Space E
  simp only [kappaParabolicConstantTerm, LinearMap.coe_comp, Function.comp_apply,
    mulLocallyConstant_apply, radicalIntegral_apply, kappaCompactAverage_apply, mul_assoc]

end LocalField

section Ambient

variable {E : Type uE} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ} (B : BlockShape n) (κ : Eˣ →* Circle)
  (hκ : Continuous κ)

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact
  parabolic_secondCountable parabolic_locallyCompact integralGL_compactSpace
  integralGL_secondCountable

variable [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]

/-- **Evaluation with arbitrary normalized Haar measures on the ambient radical.** For a Haar
measure `μU` on the radical `B.unipotentSubgroup E` of `GL_n(E)` giving `U ∩ K` volume one and
the Haar probability `μK` on `K = GL_n(𝒪_E)`, the value at `x` is
`δ_P(x)^{1/2} ∫_U ∫_K φ(k⁻¹ x u k) κ(det k) dk du`. -/
theorem kappaParabolicConstantTerm_apply_unipotentSubgroup
    (μU : Measure (B.unipotentSubgroup E)) [μU.IsHaarMeasure]
    (hU : μU {y | (y : GeneralLinear n E) ∈ integralGL E n} = 1)
    (μK : Measure (integralGL E n)) [μK.IsHaarMeasure] [IsProbabilityMeasure μK]
    (φ : SchwartzBruhat (GeneralLinear n E)) (x : B.Levi E) :
    kappaParabolicConstantTerm E B κ hκ φ x =
      ((LocalFieldData.ofInstances E).leviHalfModulus B x : ℂ) *
        ∫ y, ∫ k, φ ((k : GeneralLinear n E)⁻¹ * B.leviEmbedding E x *
          (y : GeneralLinear n E) * (k : GeneralLinear n E)) *
            ((κ (determinant (k : GeneralLinear n E)) : Circle) : ℂ) ∂μK ∂μU := by
  set e := B.unipotentAmbientEquivContinuous E
  have hval : ∀ y : B.unipotentSubgroup E,
      ((e.symm y : B.unipotentRadical E) : B.parabolic E).val = y.val := fun y =>
    congrArg Subtype.val (e.apply_symm_apply y)
  set μU' : Measure (B.unipotentRadical E) := μU.map e.symm
  have : μU'.IsHaarMeasure := e.symm.isHaarMeasure_map μU
  have hμU' : μU' {u | ((u : B.parabolic E) : GeneralLinear n E) ∈
      standardMaximalCompact E n} = 1 := by
    have hmeas : MeasurableSet {u : B.unipotentRadical E |
        ((u : B.parabolic E) : GeneralLinear n E) ∈ standardMaximalCompact E n} :=
      ((isOpen_standardMaximalCompact E n).preimage
        (continuous_subtype_val.comp continuous_subtype_val)).measurableSet
    change μU.map e.symm _ = 1
    rw [Measure.map_apply (show Measurable (e.symm : B.unipotentSubgroup E → B.unipotentRadical E)
      from e.symm.continuous.measurable) hmeas]
    convert hU using 2
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hval]
  rw [kappaParabolicConstantTerm_apply, ← eq_standardCompactHaar E n μK,
    ← eq_standardRadicalHaar E B μU' hμU']
  congr 1
  change ∫ u, (fun u : B.unipotentRadical E => ∫ k,
      ((κ (determinant (k : GeneralLinear n E)) : Circle) : ℂ) *
        φ ((k : GeneralLinear n E)⁻¹ * B.leviEmbedding E x *
          ((u : B.parabolic E) : GeneralLinear n E) * k) ∂μK) u
      ∂(μU.map e.symm.toHomeomorph.toMeasurableEquiv) = _
  rw [integral_map_equiv]
  congr 1
  funext y
  change ∫ k, ((κ (determinant (k : GeneralLinear n E)) : Circle) : ℂ) *
    φ ((k : GeneralLinear n E)⁻¹ * B.leviEmbedding E x *
      ((e.symm y : B.unipotentRadical E) : B.parabolic E).val * k) ∂μK = _
  rw [hval]
  congr 1
  funext k
  ring

end Ambient

end Langlands.BaseChange
