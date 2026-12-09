import Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneLieGroup
import Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneRegularCharacterStatement
import Langlands.Shimura.PEL.HarrisGKDeterminationCompact
import Langlands.Shimura.PEL.HarrisNormOneTemperedCompact

/-! # The regular character reduction for multiplier-one Harris summands -/

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Set Topology
open scoped Classical ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator TensorProduct

namespace Langlands.RealReductive.Bridge

open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Shimura Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "G₀" => ↥(normOneUnitary σ)
local notation "H" => ↥(multiplier σ).ker
local notation "𝔧" => normOneMatrixLie D C
local notation "I₁" => 𝓘(ℝ, ↥𝔧)
local notation "K" => (normOneCompactStabilizer D C).comap (normOneUnitary σ).subtype
local notation "K₀" => harrisCompactFactor D C

private local instance : ChartedSpace ↥𝔧 G₁ := normOneChartedSpace D C
private local instance : LieGroup I₁ ∞ G₁ := normOneLieGroup D C
private local instance : ChartedSpace ↥𝔧 G₀ := normOneUnitaryChartedSpace D C
private local instance : LieGroup I₁ ∞ G₀ := normOneUnitaryLieGroup D C
private local instance : MeasurableSpace H := borel _
private local instance : BorelSpace H := ⟨rfl⟩

private def multiplierOneCompactEquiv : K ≃ₜ* K₀ where
  toFun k := ⟨k.val.val.val, k.property, k.val.property⟩
  invFun k := ⟨(normOneUnitaryKernelEquiv σ).symm ⟨k.val, k.property.2⟩, k.property.1⟩
  left_inv _ := Subtype.ext (Subtype.ext (Subtype.ext rfl))
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp (continuous_subtype_val.comp
    continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((normOneUnitaryKernelEquiv σ).continuous_symm.comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _

section Summand

variable {D C}

variable (P : RealRepresentation.{u,v,w,h} D C) (hU : P.IsUnitaryOnNormOne)
  {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
  (hχ : HasCentralCharacter D.rationalInvolution P.linearAction χ⁻¹)
  (S : Submodule ℂ P.finitePart.toSubmodule)
  (hK : ∀ k x, x ∈ S → P.compactAction k x ∈ S)
  (hL : ∀ X x, x ∈ S → P.lie X x ∈ S)

local notation "W" => harrisSummandClosure P S

private abbrev multiplierOneSummandAction : G₀ →* (W →L[ℂ] W) :=
  (harrisSummandAction P hU hχ S hK hL).comp
    (normOneUnitaryKernelEquiv σ).toMulEquiv.toMonoidHom

private theorem isAdmissible_multiplierOneSummandAction :
    Langlands.Archimedean.IsAdmissible (multiplierOneSummandAction P hU hχ S hK hL) K := by
  let : Module.Finite ℚ A := D.finite_rat
  intro d τ hτ
  let e := multiplierOneCompactEquiv D C
  let τ₀ := τ.comp e.symm.toMulEquiv.toMonoidHom
  let V := Langlands.Archimedean.intertwiners P.action K₀ d τ₀
  let : FiniteDimensional ℂ V := isAdmissible_harrisCompactFactor P hχ d τ₀ (hτ.comp e.continuous_symm)
  let T : Langlands.Archimedean.intertwiners
      (multiplierOneSummandAction P hU hχ S hK hL) K d τ →ₗ[ℂ] V :=
    { toFun := fun t => ⟨(W).subtype.comp t.val, fun k x => by
        have ht := congrArg (fun y : W => (y : P.Space)) (t.property (e.symm k) x)
        change (t.val (τ₀ k *ᵥ x) : P.Space) =
          P.action (e (e.symm k)).val (t.val x : P.Space) at ht
        rw [e.apply_symm_apply] at ht
        exact ht⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective T
  intro t t' htt'
  exact Subtype.ext (LinearMap.ext fun x => Subtype.ext
    (congrArg (fun v : V => v.val x) htt'))

private def multiplierOneSummandRepresentation
    (hirr : IsIrreducibleGKModule (restrictCompactAction P.compactAction S hK)
      (restrictLieAction P.lie S hL)) : IrreducibleUnitaryHilbertRepresentation.{w,h} G₀ K where
  Space := W
  completeSpace := (S.map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure.completeSpace_coe
  action := multiplierOneSummandAction P hU hχ S hK hL
  continuous_action := (isContinuousRepresentation_harrisSummandAction P hU hχ S hK hL).comp
    ((normOneUnitaryKernelEquiv σ).continuous.prodMap continuous_id)
  unitary g := inner_harrisSummandAction P hU hχ S hK hL (normOneUnitaryKernelEquiv σ g)
  irreducible := by
    have h := isTopologicallyIrreducible_harrisSummandAction P hU hχ S hK hL hirr
    refine ⟨h.1, fun V hV hs => h.2 V hV ?_⟩
    intro g x hx
    obtain ⟨y, rfl⟩ := (normOneUnitaryKernelEquiv σ).surjective g
    exact hs y x hx
  admissible := isAdmissible_multiplierOneSummandAction P hU hχ S hK hL

end Summand

omit [IsScalarTower E F A] in
private theorem measurePreserving_multiplierOneEquiv (μ : Measure G₁) :
    MeasurePreserving (normOneUnitaryKernelEquiv σ)
      (μ.comap (normOneUnitary σ).subtype) (μ.comap (harrisMultiplierOneInclusion D)) := by
  let e := (normOneUnitaryKernelEquiv σ).toHomeomorph.toMeasurableEquiv
  let j := harrisMultiplierOneInclusion D
  have hj : MeasurableEmbedding j := (isOpenEmbedding_harrisMultiplierOneInclusion D).measurableEmbedding
  have hν : μ.comap (normOneUnitary σ).subtype = (μ.comap j).comap e := by
    rw [Measure.comap_comap e.measurableEmbedding.measurableSet_image' hj.injective
      hj.measurableSet_image']
    rfl
  refine ⟨e.measurable, ?_⟩
  change (μ.comap (normOneUnitary σ).subtype).map e = μ.comap j
  rw [hν, e.measurableEmbedding.map_comap, range_eq_univ.mpr e.surjective, Measure.restrict_univ]

private def multiplierOneTest {χ : Subgroup.center G →* ℂˣ} (f : TestFunction σ χ) :
    ManifoldTestFunction I₁ G₀ := by
  let : IsTopologicalGroup G₁ := topologicalGroup_of_lieGroup I₁ ∞
  have hs : IsSmoothOnNormOne σ (fun g : G₁ => f.toFun g.val) := by
    intro d b g₀
    obtain ⟨Ω, F, hΩ, hg₀, hF, hf⟩ := f.smooth d b g₀.val
    exact ⟨Ω, F, hΩ, hg₀, hF, fun g hg => hf g.val hg⟩
  exact ⟨fun g => f.toFun g.val.val,
    ((isSmoothOnNormOne_iff_contMDiff D C _).mp hs).comp (contMDiff_normOneUnitary_subtype D C),
    f.compact.comp_isClosedEmbedding
      ((normOneUnitary σ).isClosed_of_isOpen (isOpen_normOneUnitary σ)).isClosedEmbedding_subtypeVal⟩

/-- General Harish-Chandra regularity gives the character function of every irreducible
multiplier-one Harris summand. -/
def HarrisMultiplierOneRegularCharacterReductionStatement : Prop :=
  HarishChandraRegularCharacterStatement.{u,u,w,h} →
    HarrisMultiplierOneRegularCharacterStatement.{u,v,w,h} D C

theorem harrisMultiplierOneRegularCharacterReduction :
    HarrisMultiplierOneRegularCharacterReductionStatement.{u,v,w,h} D C := by
  intro hreg χ μ hμ P hU hχ S hK hL hirr
  let : Module.Finite ℚ A := D.finite_rat
  let : μ.IsHaarMeasure := hμ
  let : T2Space G₁ := t2Space_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let : SecondCountableTopology G₀ :=
    (IsEmbedding.subtypeVal (p := fun g : G₁ => g ∈ normOneUnitary σ)).secondCountableTopology
  let ν := μ.comap (normOneUnitary σ).subtype
  let νH := μ.comap (harrisMultiplierOneInclusion D)
  let : ν.IsHaarMeasure := isHaarMeasure_comap_normOneUnitary σ μ
  let π := multiplierOneSummandRepresentation P hU hχ S hK hL hirr
  have hmax := normOneCompactStabilizer_isMaximalCompact_multiplierKernel D C
  obtain ⟨Θ, hΘ, _, htrace⟩ :=
    hreg ↥𝔧 ↥𝔧 I₁ G₀ (isHarishChandraClass_normOneUnitary D C) K hmax.1 hmax.2 ν π
  let e := (normOneUnitaryKernelEquiv σ).toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e ν νH := measurePreserving_multiplierOneEquiv D μ
  refine ⟨Θ ∘ e.symm, ?_, ?_⟩
  · exact hΘ.comp (normOneUnitaryKernelEquiv σ).continuous_symm.continuousOn
      fun _ hg => isHarishChandraRegular_normOneUnitary D C hg
  · intro f _
    let f₀ := multiplierOneTest D C f
    obtain ⟨hint, htc, htr⟩ := htrace f₀
    let FΘ (g : H) := f.toFun g.val * Θ (e.symm g)
    have hFΘ : FΘ ∘ e = fun g : G₀ => (f₀ : G₀ → ℂ) g * Θ g := by
      funext g
      change f.toFun g.val.val * Θ (e.symm (e g)) = f.toFun g.val.val * Θ g
      rw [e.symm_apply_apply]
    change Integrable FΘ νH ∧ ClozelRealPlace.HasTrace _ νH _ 1 (∫ g, FΘ g ∂νH)
    refine ⟨?_, π.integratedAction I₁ ν f₀, htc, ?_, ?_⟩
    · rw [← he.integrable_comp_emb e.measurableEmbedding, hFΘ]
      exact hint
    · calc
        _ = ∫ g, (f₀ : G₀ → ℂ) g * Θ g ∂ν := htr
        _ = ∫ g, (FΘ ∘ e) g ∂ν :=
          congrArg (fun F : G₀ → ℂ => ∫ g, F g ∂ν) hFΘ.symm
        _ = ∫ g, FΘ g ∂νH := he.integral_comp' FΘ
    · intro x
      let Fx (g : H) := f.toFun g.val • harrisSummandAction P hU hχ S hK hL g x
      change Integrable Fx νH ∧ π.integratedAction I₁ ν f₀ x = ∫ g, Fx g ∂νH
      rw [← he.integrable_comp_emb e.measurableEmbedding, ← he.integral_comp' Fx]
      refine ⟨?_, π.integratedAction_apply I₁ ν f₀ x⟩
      have hcx : Continuous (fun g : G₀ => π.action g x) :=
        π.continuous_action.comp (continuous_id.prodMk continuous_const)
      exact (f₀.contMDiff.continuous.smul hcx).integrable_of_hasCompactSupport
        f₀.hasCompactSupport.smul_right

end Langlands.RealReductive.Bridge
