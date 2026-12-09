import Langlands.Representation.Archimedean.CompactUnitaryFiniteDensity
import Langlands.Representation.Archimedean.TranslatedTraceBound
import Langlands.Representation.Unitary.OpenSubgroupSandwichBound
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerHaar
import Langlands.Shimura.PEL.HarrisNormOneCharacterEigendistribution
import Langlands.Shimura.PEL.HarrisNormOneConstituentCoefficients
import Langlands.Shimura.PEL.HarrisNormOneGroupChart
import Langlands.Shimura.Unitary.HarrisBallTemperedSandwichDecay
import Langlands.Shimura.Unitary.HarrisUnitaryReindex

/-! # Translated tempered character pairings on the Harris norm-one group -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure Set
open scoped Classical CompactlySupported ContDiff ENNReal InnerProductSpace Manifold Matrix.Norms.Operator
open Langlands.Analysis Langlands.Archimedean Langlands.LinearLieGroup Langlands.QuotientIntegration

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)
  {J : Type} [Fintype J] [DecidableEq J] (re : (E →+* ℝ) ≃ J)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "G₊" => normOneUnitary σ
local notation "𝔧" => normOneMatrixLie D C
local notation "I₁" => 𝓘(ℝ, ↥𝔧)
local notation "Test" => ManifoldTestFunction I₁ G₁
local notation "H" => HarrisUnitaryGroup (r + 2) J (re C.distinguished)
local notation "e" => (D.harrisNormOneGroupChart C).trans (harrisUnitaryReindex re C.distinguished)

private local instance : IsTopologicalGroup G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  infer_instance

private local instance : T2Space G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact t2Space_normOne σ

private local instance : SecondCountableTopology G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact secondCountableTopology_normOne σ

private local instance : LocallyCompactSpace G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact locallyCompactSpace_normOne σ

private local instance : ChartedSpace ↥𝔧 G₁ := normOneChartedSpace D C
private local instance : LieGroup I₁ ∞ G₁ := normOneLieGroup D C

/-- The positive boost pulled back along the reindexed unitary chart. -/
def harrisNormOneBoost (t : ℝ) : G₊ :=
  (e).symm (harrisBallBoost J (re C.distinguished) r t)

local notation "a" => harrisNormOneBoost D C re

private theorem normOne_closedLinearRealization :
    IsClosedLinearRealization I₁ (normOneMatrixUnit D C) := by
  let : ChartedSpace ↥𝔧 ↥(normOneMatrixUnit D C).range := normOneMatrixChartedSpace D C
  obtain ⟨he, he'⟩ := contMDiff_normOneMatrixEquiv D C
  refine ⟨isClosedEmbedding_normOneMatrixUnit D C,
    ((normOneMatrixExp D C).contMDiff_val ∞).comp he, ?_⟩
  intro m p hp
  have h : ContMDiff 𝓘(ℝ, Fin m → ℝ) I₁ ∞ (fun x => normOneMatrixEquiv D C (p x)) :=
    fun x => (normOneMatrixExp D C).contMDiffAt_of_val hp.contMDiff.contMDiffAt
  simpa only [Function.comp_def, ContinuousMulEquiv.symm_apply_apply] using he'.comp h

omit [IsScalarTower E F A] in
private theorem dense_hilbert_finitePart {K : Subgroup G₁}
    (π : IrreducibleUnitaryHilbertRepresentation.{w,h} G₁ K) (hK : IsCompact (K : Set G₁)) :
    Dense (π.finitePart.toSubmodule : Set π.Space) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ν : Measure K := haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let : IsProbabilityMeasure ν := ⟨haarMeasure_self⟩
  exact dense_finiteVectors_of_compactUnitary ν (π.action.comp K.subtype)
    (π.continuous_action.comp (continuous_subtype_val.prodMap continuous_id))
    (fun k x y => π.unitary k.val x y)

set_option maxHeartbeats 1300000 in
private theorem normOne_hilbert_sandwichDecay (μ : Measure G₁) [μ.IsHaarMeasure]
    {K : Subgroup G₁} (π : IrreducibleUnitaryHilbertRepresentation.{w,h} G₁ K)
    (hK : IsCompact (K : Set G₁)) (hπ : π.IsTempered μ)
    (s : ℝ) (hs : 0 < s) (hsr : s < (r : ℝ) + 1) :
    ∀ f g : C_c(G₁, ℂ), ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t →
      ‖integratedCompactSupportAction π.action π.continuous_action μ f *
        π.action (a t).val * integratedCompactSupportAction π.action π.continuous_action μ g‖ ≤
        B * Real.exp (-s * t) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : μ.IsMulRightInvariant := isMulRightInvariant_normOne D C μ
  let ν := μ.comap (G₊).subtype
  let : ν.IsHaarMeasure := isHaarMeasure_comap_normOneUnitary σ μ
  let : ν.IsMulRightInvariant := Measure.IsMulRightInvariant.comap (mH := inferInstance) μ
    (f := (G₊).subtype) (isOpen_normOneUnitary σ).isOpenEmbedding_subtypeVal.measurableEmbedding
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : SecondCountableTopology G₊ := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology H := (e).symm.toHomeomorph.secondCountableTopology
  let : MeasurableMul₂ H := ⟨continuous_mul.measurable⟩
  let τ := ν.map (e)
  let : τ.IsHaarMeasure := (e).isHaarMeasure_map ν
  let : τ.IsMulRightInvariant := isMulRightInvariant_map (e) ν
  let π₀ := π.action.comp (G₊).subtype
  have hπ₀ : IsContinuousRepresentation π₀ :=
    π.continuous_action.comp (continuous_subtype_val.prodMap continuous_id)
  let πH := π₀.comp (e).symm.toMonoidHom
  have hπH : IsContinuousRepresentation πH :=
    hπ₀.comp ((e).symm.continuous.prodMap continuous_id)
  have he : MeasurableEmbedding (e : G₊ → H) := (e).toHomeomorph.measurableEmbedding
  have hLp (v : π.Space) (hv : v ∈ π.finitePart.toSubmodule) (p : ℝ) (hp : 2 < p) :
      MemLp (fun z => ⟪v, πH z v⟫_ℂ) (ENNReal.ofReal p) τ := by
    apply he.memLp_map_measure_iff.mpr
    have h := memLp_comap_normOneUnitary_iff σ μ (p := ENNReal.ofReal p)
      (f := fun z => ⟪v, π.action z v⟫_ℂ)
    have hsub := h.mpr ((hπ p hp ⟨v, hv⟩ ⟨v, hv⟩).mono_measure Measure.restrict_le_self)
    convert hsub using 1
    funext z
    change ⟪v, π₀ ((e).symm ((e) z)) v⟫_ℂ = ⟪v, π₀ z v⟫_ℂ
    rw [ContinuousMulEquiv.symm_apply_apply]
  let lift (f : C_c(G₊, ℂ)) : C_c(H, ℂ) :=
    ⟨⟨fun z => f ((e).symm z), f.continuous.comp (e).symm.continuous⟩,
      f.hasCompactSupport.comp_homeomorph (e).symm.toHomeomorph⟩
  have hop (f : C_c(G₊, ℂ)) :
      integratedCompactSupportAction πH hπH τ (lift f) =
        integratedCompactSupportAction π₀ hπ₀ ν f := by
    ext v
    rw [integratedCompactSupportAction_apply, integratedCompactSupportAction_apply]
    exact (he.integral_map (fun z => lift f z • πH z v)).trans (by
      apply integral_congr_ae
      filter_upwards with z
      change f ((e).symm ((e) z)) • π₀ ((e).symm ((e) z)) v = f z • π₀ z v
      rw [ContinuousMulEquiv.symm_apply_apply])
  let T := Ici (0 : ℝ)
  let weight (t : T) := Real.exp (-s * t.val)
  have hsub (f g : C_c(G₊, ℂ)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : T,
      ‖integratedCompactSupportAction π₀ hπ₀ ν f *
        π.action (a t.val).val * integratedCompactSupportAction π₀ hπ₀ ν g‖ ≤
        B * weight t := by
    obtain ⟨B, hB, hbound⟩ := harrisBallTemperedSandwichDecay τ πH hπH
      (fun z x y => π.unitary ((e).symm z).val x y)
      π.finitePart.toSubmodule (dense_hilbert_finitePart D π hK) hLp s hs hsr (lift f) (lift g)
    refine ⟨B, hB, fun t => ?_⟩
    rw [← hop f, ← hop g]
    exact hbound t.val t.property
  have hnorm (g : G₁) (x : π.Space) : ‖π.action g x‖ = ‖x‖ :=
    (LinearMap.norm_map_iff_inner_map_map (π.action g)).2 (π.unitary g) x
  have hb := openSubgroupSandwichBound π.action π.continuous_action μ G₊
    (isOpen_normOneUnitary σ) (normOneUnitary_eq_top_or_index_eq_two σ) hnorm T
    (fun t => a t.val) weight hsub
  intro f g
  obtain ⟨B, hB, hbound⟩ := hb f g
  exact ⟨B, hB, fun t ht => hbound ⟨t, ht⟩⟩

/-- Pairing a tempered regular character against a fixed test translated along the
positive split ray decays at every positive rate below the radial exponent. -/
def HarrisNormOneTranslatedCharacterDecayStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure (normOne D.rationalInvolution)),
    μ.IsHaarMeasure →
    ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
      P.IsTempered μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
      P.IsRegularCharacterFunction μ χ Θ →
      ∀ s : ℝ, 0 < s → s < (r : ℝ) + 1 →
        ∀ f : Test, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t →
          Integrable (fun x : G₁ => (f : G₁ → ℂ) x * Θ ((a t).val * x).val) μ ∧
            ‖∫ x : G₁, (f : G₁ → ℂ) x * Θ ((a t).val * x).val ∂μ‖ ≤ B * Real.exp (-s * t)

set_option maxHeartbeats 4000000 in
theorem harrisNormOneTranslatedCharacterDecay :
    HarrisNormOneTranslatedCharacterDecayStatement.{u,v,w,h} D C re := by
  intro χ μ hμ P Θ hP hχ hΘ s hs hsr f
  let : μ.IsHaarMeasure := hμ
  obtain ⟨K, hK, _, π, T, hπ, _, hT⟩ :=
    harrisNormOneCharacterEigendistribution D C χ μ hμ P Θ hP hχ hΘ
  let toCompact (g : Test) : C_c(G₁, ℂ) :=
    ⟨⟨g, g.contMDiff.continuous⟩, g.hasCompactSupport⟩
  have hop (g : Test) : π.integratedAction I₁ μ g =
      integratedCompactSupportAction π.action π.continuous_action μ (toCompact g) := by
    ext v
    rfl
  let S := ULift.{h} (Ici (0 : ℝ))
  let weight (t : S) := Real.exp (-s * t.down.val)
  have hSand (g k : Test) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : S,
      ‖π.integratedAction I₁ μ g * π.action (a t.down.val).val * π.integratedAction I₁ μ k‖ ≤
        B * weight t := by
    obtain ⟨B, hB, hbound⟩ := normOne_hilbert_sandwichDecay D C re μ π hK hπ s hs hsr
      (toCompact g) (toCompact k)
    refine ⟨B, hB, fun t => ?_⟩
    rw [hop g, hop k]
    exact hbound t.down.val t.down.property
  obtain ⟨B, hB, htrace⟩ := translatedTraceBound (E := ↥𝔧) π μ
    (ρ := normOneMatrixUnit D C) (normOne_closedLinearRealization D C) (fun g => (hT g).1)
    S (fun t => (a t.down.val).val) weight hSand f
  refine ⟨B, hB, fun t ht => ?_⟩
  let b := (a t).val
  let f' := leftTranslateManifoldTest I₁ b f
  let z (x : G₁) := (f' : G₁ → ℂ) x * Θ x.val
  have hm := measurePreserving_mul_left μ b
  have hcompose (x : G₁) : z (b * x) = (f : G₁ → ℂ) x * Θ (b * x).val := by
    simp only [z, f', leftTranslateManifoldTest_apply, inv_mul_cancel_left]
  refine ⟨(hm.integrable_comp_of_integrable (hT f').2.1).congr
    (Filter.Eventually.of_forall hcompose), ?_⟩
  have hi := hm.integral_comp (Homeomorph.mulLeft b).measurableEmbedding z
  simp_rw [hcompose] at hi
  rw [hi, ← (hT f').2.2.2, (hT f').2.2.1]
  exact htrace ⟨⟨t, ht⟩⟩

end Langlands.Shimura.KottwitzReal
