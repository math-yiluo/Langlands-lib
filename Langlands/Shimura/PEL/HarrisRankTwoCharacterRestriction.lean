import Langlands.Shimura.PEL.HarrisRankTwoTraceRestriction
import Langlands.Shimura.PEL.HarrisRegularCharacterConjugacy

/-! # Pointwise character restriction for the single-place rank-two Harris group -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Set Filter Topology
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open scoped Classical TensorProduct InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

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
local notation "H" => ↥(multiplier σ).ker
local notation "i₁" => harrisMultiplierOneInclusion D
local notation "reg" => {g : H | IsRegularSemisimple D C g.val}

private local instance : MeasurableSpace (multiplier D.rationalInvolution).ker := borel _
private local instance : BorelSpace (multiplier D.rationalInvolution).ker := ⟨rfl⟩

/-- A continuous regular-locus representative of a multiplier-one operator
trace, tested on restrictions of the supported Harris tests. -/
def IsMultiplierOneRegularCharacter
    {V : Type h} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (R : H → V →L[ℂ] V) (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ) (Ψ : H → ℂ) : Prop :=
  ContinuousOn Ψ reg ∧
    ∀ f : TestFunction σ χ, (∀ g : G₁, multiplier σ g.val ≠ 1 → f.toFun g.val = 0) →
      Integrable (fun g : H => f.toFun g.val * Ψ g) (μ.comap (i₁)) ∧
        ClozelRealPlace.HasTrace R (μ.comap (i₁)) (fun g : H => f.toFun g.val) 1
          (∫ g : H, f.toFun g.val * Ψ g ∂(μ.comap (i₁)))

private theorem cloTrace_unique {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {R : X → V →L[ℂ] V} {ν : Measure X}
    {f : X → ℂ} {z z' : ℂ} (h : ClozelRealPlace.HasTrace R ν f 1 z)
    (h' : ClozelRealPlace.HasTrace R ν f 1 z') : z = z' := by
  obtain ⟨B, _, hB, hI⟩ := h
  obtain ⟨B', _, hB', hI'⟩ := h'
  have he : B = B' := ContinuousLinearMap.ext fun x => (hI x).2.trans (hI' x).2.symm
  rw [← hB, he, hB']

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {V₀ : Type a} [AddCommGroup V₀] [Module L V₀] [FiniteDimensional L V₀]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation V₀)

private theorem eqOn_multiplierOne_of_test_integrals_eq
    (hirr : IsIrreducibleCoefficient D ρ)
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (μ : Measure G₁) [μ.IsHaarMeasure] {Θ Ψ : H → ℂ}
    (hΘ : ContinuousOn Θ reg) (hΨ : ContinuousOn Ψ reg)
    (h : ∀ f : TestFunction σ χ, (∀ g : G₁, multiplier σ g.val ≠ 1 → f.toFun g.val = 0) →
      Integrable (fun g : H => f.toFun g.val * (Θ g - Ψ g)) (μ.comap (i₁)) ∧
        (∫ g : H, f.toFun g.val * (Θ g - Ψ g) ∂(μ.comap (i₁))) = 0) :
    EqOn Θ Ψ reg := by
  let : Module.Finite ℚ A := D.finite_rat
  let : (μ.comap (i₁)).IsHaarMeasure := isHaarMeasure_comap_harrisMultiplierOneInclusion D μ
  intro x hx
  by_contra hne
  let Δ (g : H) := Θ g - Ψ g
  have hΔx : Δ x ≠ 0 := sub_ne_zero.mpr hne
  have hn : reg ∈ 𝓝 x :=
    ((isOpen_isRegularSemisimple D C).preimage continuous_subtype_val).mem_nhds hx
  have hΔ : ContinuousAt Δ x := (hΘ.continuousAt hn).sub (hΨ.continuousAt hn)
  let ℓ : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
    ((ContinuousLinearMap.mul ℂ ℂ (star (Δ x))).restrictScalars ℝ)
  have hpos : 0 < ℓ (Δ x) := by
    change 0 < (starRingEnd ℂ (Δ x) * Δ x).re
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hΔx
  have hℓΔ : ContinuousAt (fun g => ℓ (Δ g)) x := ℓ.continuous.continuousAt.comp' hΔ
  let U := {g : H | 0 < ℓ (Δ g)}
  have hU : U ∈ 𝓝 x := hℓΔ.eventually (Ioi_mem_nhds hpos)
  have ho := isOpenEmbedding_harrisMultiplierOneInclusion D
  obtain ⟨b, hb, hbs, hbc, hB, hnonneg, hbx⟩ :=
    exists_normOne_smoothBump D C ((i₁) x) (ho.image_mem_nhds.mpr hU)
  let f := TestFunction.ofNormOne_coefficientCharacter D C ρ hirr hχ _ hbs
    (hbc.comp_left Complex.ofReal_zero)
  have hfg (g : G₁) : f.toFun g.val = (b g : ℂ) := by
    simp only [f, TestFunction.ofNormOne_coefficientCharacter, TestFunction.ofNormOne_apply]
  have hf (g : G₁) (hg : multiplier σ g.val ≠ 1) : f.toFun g.val = 0 := by
    rw [hfg]
    by_contra hne'
    have hbg : b g ≠ 0 := fun hzero => hne' (by simp [hzero])
    obtain ⟨y, _, rfl⟩ := hB (subset_tsupport _ hbg)
    exact hg y.prop
  let j (g : H) := b ((i₁) g) * ℓ (Δ g)
  have hpt (g : H) : ℓ (f.toFun g.val * Δ g) = j g := by
    change ℓ (f.toFun ((i₁) g).val * Δ g) = _
    rw [hfg]
    exact ℓ.map_smul (b ((i₁) g)) (Δ g)
  have hj : Integrable j (μ.comap (i₁)) :=
    (ℓ.integrable_comp (h f hf).1).congr (Eventually.of_forall hpt)
  have hz : (∫ g : H, j g ∂(μ.comap (i₁))) = 0 := by
    simp_rw [← hpt]
    rw [ℓ.integral_comp_comm (h f hf).1, (h f hf).2, map_zero]
  have hjx : 0 < j x := by simpa [j, hbx] using hpos
  have hcont : ContinuousAt j x := (hb.continuousAt.comp ho.continuous.continuousAt).mul hℓΔ
  have hjnonneg (g : H) : 0 ≤ j g := by
    by_cases hbg : b ((i₁) g) = 0
    · simp [j, hbg]
    · obtain ⟨y, hy, hy'⟩ := hB (subset_tsupport _ hbg)
      have hgy : y = g := ho.injective hy'
      exact mul_nonneg (hnonneg _) (show 0 < ℓ (Δ g) from hgy ▸ hy).le
  have hjpos : 0 < ∫ g : H, j g ∂(μ.comap (i₁)) :=
    (integral_pos_iff_support_of_nonneg hjnonneg hj).2
      (measure_pos_of_mem_nhds _ (hcont.eventually_ne hjx.ne'))
  exact (ne_of_gt hjpos) hz

/-- If the summand closure fills the Hilbert space, its multiplier-one
character agrees with the full character at regular multiplier-one points. -/
theorem eqOn_of_multiplierOneRegularCharacter_of_closure_eq_top
    (hirr : IsIrreducibleCoefficient D ρ)
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (μ : Measure G₁) [μ.IsHaarMeasure] (P : RealRepresentation.{u,v,w,h} D C)
    (hU : P.IsUnitaryOnNormOne) (hχπ : HasCentralCharacter σ P.linearAction χ⁻¹)
    (S : Submodule ℂ P.finitePart.toSubmodule)
    (hK : ∀ k x, x ∈ S → P.compactAction k x ∈ S)
    (hL : ∀ X x, x ∈ S → P.lie X x ∈ S)
    (hS : harrisSummandClosure P S = ⊤)
    {Θ : G → ℂ} (hΘ : P.IsRegularCharacterFunction μ χ Θ) :
    let R₀ := harrisSummandAction P hU hχπ S hK hL
    letI : CompleteSpace (harrisSummandClosure P S) :=
      (S.map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure.completeSpace_coe
    ∀ Ψ : H → ℂ, IsMultiplierOneRegularCharacter D C (fun g => R₀ g) μ χ Ψ →
      EqOn (fun g : H => Θ g.val) Ψ reg := by
  intro R₀ Ψ hΨ
  let T := harrisSummandClosure P S
  let : CompleteSpace T :=
    (S.map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure.completeSpace_coe
  apply eqOn_multiplierOne_of_test_integrals_eq D C ρ hirr hχ μ
    (hΘ.1.comp continuous_subtype_val.continuousOn fun _ hg => hg) hΨ.1
  intro f hf
  have hfull := hΘ.2.2 f
  obtain ⟨z₀, z₁, hz, hz₀, B, _, hBtrace, _⟩ :=
    harrisMultiplierOneTraceSplit D C P μ f.toFun _ hfull.2 hf T
  have hbot : Tᗮ = (⊥ : Submodule ℂ P.Space) := by
    change (harrisSummandClosure P S)ᗮ = _
    rw [hS, Submodule.top_orthogonal_eq_bot]
  have hB : B = 0 := by
    have hzero (x : Tᗮ) : x = 0 := by
      apply Subtype.ext
      exact (Submodule.mem_bot ℂ).mp ((le_of_eq hbot) x.prop)
    apply ContinuousLinearMap.ext
    intro x
    rw [hzero (B x), zero_apply]
  rw [hB, operatorTrace_zero] at hBtrace
  have hcomp (g : H) : orthogonalCompression T (P.action g.val) = R₀ g := by
    ext x
    exact subtype_orthogonalCompression_apply T _ (fun x => (R₀ g x).prop) x
  simp_rw [hcomp] at hz₀
  have hΨf := hΨ.2 f hf
  have hsame := cloTrace_unique hz₀ hΨf.2
  have hΘres := integrable_integral_multiplierOne D hfull.1 (fun g hg => by rw [hf g hg, zero_mul])
  have hΘi : Integrable (fun g : H => f.toFun g.val * Θ g.val) (μ.comap (i₁)) := hΘres.1
  have hΘeq : (∫ g : H, f.toFun g.val * Θ g.val ∂(μ.comap (i₁))) =
      ∫ g : G₁, f.toFun g.val * Θ g.val ∂μ := hΘres.2
  simp_rw [Function.comp_apply, mul_sub]
  refine ⟨hΘi.sub hΨf.1, ?_⟩
  rw [integral_sub hΘi hΨf.1, hΘeq, hz, ← hsame, ← hBtrace, add_zero, sub_self]

section RankTwo

variable {D₂ : CentralSimpleUnitaryData E F A 2}
  {C₂ : HarrisSignatureCharts D₂.toSecondKindInvolution 2 Φ}
  (P : RealRepresentation.{u,v,w,h} D₂ C₂)
  (hone : ∀ τ : E →+* ℝ, τ = C₂.distinguished)
  {χ : Subgroup.center (D₂.rationalInvolution.Points ℝ) →* ℂˣ}
  (hU : P.IsUnitaryOnNormOne)
  (hχπ : HasCentralCharacter D₂.rationalInvolution P.linearAction χ⁻¹)

local notation "σ₂" => D₂.rationalInvolution
local notation "G₂" => AlgebraInvolution.Points σ₂ ℝ
local notation "G₁₂" => ↥(normOne σ₂)
local notation "H₂" => ↥(multiplier σ₂).ker
local notation "j₁" => harrisMultiplierOneInclusion D₂
local notation "s" => HarrisRankTwo.swapPoint D₂ C₂ hone
local notation "c" => harrisRankTwoMultiplierOneSwap hone

/-- On the regular multiplier-one locus the full rank-two character is the
sum of one summand character and its swap conjugate, whenever the summand
character represents the restricted trace. -/
def HarrisRankTwoCharacterRestrictionStatement (μ : Measure G₁₂) [μ.IsHaarMeasure] (Θ : G₂ → ℂ) :
    Prop :=
  ∃ (S : Submodule ℂ P.finitePart.toSubmodule)
    (hK : ∀ k x, x ∈ S → P.compactAction k x ∈ S)
    (hL : ∀ X x, x ∈ S → P.lie X x ∈ S),
    IsIrreducibleGKModule (restrictCompactAction P.compactAction S hK)
      (restrictLieAction P.lie S hL) ∧
      let R₀ := harrisSummandAction P hU hχπ S hK hL
      letI : CompleteSpace (harrisSummandClosure P S) :=
        (S.map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure.completeSpace_coe
      ∀ Ψ : H₂ → ℂ, IsMultiplierOneRegularCharacter D₂ C₂ (fun g => R₀ g) μ χ Ψ →
        ∀ x : H₂, IsRegularSemisimple D₂ C₂ x.val → Θ x.val = Ψ x + Ψ ((c) x)

include hU hχπ hone in
theorem harrisRankTwoCharacterRestriction
    (ρ₂ : (AlgebraInvolution.baseChange σ₂ L).AlgebraicRepresentation V₀)
    (hirr : IsIrreducibleCoefficient D₂ ρ₂)
    (hχ : HasCentralCharacter σ₂ (D₂.coefficientRepresentation ρ₂) χ)
    (μ : Measure G₁₂) [μ.IsHaarMeasure] (hdisc : P.IsDiscreteSeries μ)
    (hinf : HasDualInfinitesimalCharacter D₂ C₂ ρ₂ P)
    (Θ : G₂ → ℂ) (hΘ : P.IsRegularCharacterFunction μ χ Θ) :
    HarrisRankTwoCharacterRestrictionStatement P hone hU hχπ μ Θ := by
  let : Module.Finite ℚ A := D₂.finite_rat
  obtain ⟨S, hK, hL, hirrS, hsplit⟩ :=
    harrisRankTwoTraceRestriction P hone hχπ hU ρ₂ hirr hinf μ hdisc
  refine ⟨S, hK, hL, hirrS, ?_⟩
  intro R₀ Ψ hΨ
  let b : G₁₂ := ⟨s, by
    change (multiplier σ₂ s) ^ 2 = 1
    rw [HarrisRankTwo.swapPoint_multiplier]
    simp⟩
  have hc := measurePreserving_harrisRankTwoMultiplierOneSwap hone μ
  have hcReg : MapsTo (c) {g : H₂ | IsRegularSemisimple D₂ C₂ g.val}
      {g : H₂ | IsRegularSemisimple D₂ C₂ g.val} := by
    intro g hg
    apply IsRegularSemisimple.of_isStablyConjugate D₂ C₂ hg
    apply isStablyConjugate_of_isConj D₂
    exact isConj_iff.mpr ⟨s, by rw [coe_harrisRankTwoMultiplierOneSwap, HarrisRankTwo.swapPoint_inv]⟩
  refine eqOn_multiplierOne_of_test_integrals_eq D₂ C₂ ρ₂ hirr hχ μ
    (hΘ.1.comp continuous_subtype_val.continuousOn fun _ hg => hg)
    (hΨ.1.add (hΨ.1.comp (c).continuous.continuousOn hcReg)) ?_
  intro f hf
  let f' := conjugateTest D₂ b f
  have hf' (g : G₁₂) (hg : multiplier σ₂ g.val ≠ 1) : f'.toFun g.val = 0 := by
    change f.toFun (b⁻¹ * g * b).val = 0
    apply hf
    change multiplier σ₂ (b.val⁻¹ * g.val * b.val) ≠ 1
    rw [map_mul, map_mul, map_inv, mul_comm _ (multiplier σ₂ g.val),
      mul_assoc, inv_mul_cancel, mul_one]
    exact hg
  have heq (g : H₂) : f'.toFun g.val = f.toFun ((c) g).val := by
    change f.toFun (s⁻¹ * g.val * s) = _
    rw [HarrisRankTwo.swapPoint_inv, coe_harrisRankTwoMultiplierOneSwap]
  obtain ⟨z₀, z₁, hz, hz₀, hz₁⟩ := hsplit f.toFun _ (hΘ.2.2 f).2 hf
  obtain ⟨hfΨ, hfTr⟩ := hΨ.2 f hf
  obtain ⟨hf'Ψ, hf'Tr⟩ := hΨ.2 f' hf'
  have heq₀ := cloTrace_unique hz₀ hfTr
  have htest : (fun g : H₂ => f'.toFun g.val) = (fun g : H₂ => f.toFun g.val) ∘ (c) := funext heq
  have hTr' : ClozelRealPlace.HasTrace (fun g : H₂ => R₀ g) (μ.comap (j₁))
      ((fun g : H₂ => f.toFun g.val) ∘ (c)) 1
      (∫ g : H₂, f'.toFun g.val * Ψ g ∂(μ.comap (j₁))) := by
    rw [← htest]
    exact hf'Tr
  have heq₁ := cloTrace_unique hz₁ hTr'
  let F (g : H₂) := f.toFun g.val * Ψ ((c) g)
  have hF (g : H₂) : F ((c) g) = f'.toFun g.val * Ψ g := by
    change f.toFun ((c) g).val * Ψ ((c) ((c) g)) = _
    rw [← heq, show (c) ((c) g) = g from (c).left_inv g]
  have hInt : Integrable F (μ.comap (j₁)) :=
    (hc.integrable_comp_emb (c).measurableEmbedding).mp (hf'Ψ.congr (Eventually.of_forall fun g =>
      (hF g).symm))
  have hFint := hc.integral_comp (c).measurableEmbedding F
  simp_rw [hF] at hFint
  have hΘres := integrable_integral_multiplierOne D₂ (hΘ.2.2 f).1
    (fun g hg => by rw [hf g hg, zero_mul])
  have hΘint : Integrable (fun g : H₂ => f.toFun g.val * Θ g.val) (μ.comap (j₁)) := hΘres.1
  have hΘeq : (∫ g : H₂, f.toFun g.val * Θ g.val ∂(μ.comap (j₁))) =
      ∫ g : G₁₂, f.toFun g.val * Θ g.val ∂μ := hΘres.2
  simp_rw [mul_sub, mul_add]
  refine ⟨hΘint.sub (hfΨ.add hInt), ?_⟩
  change (∫ g : H₂, f.toFun g.val * Θ g.val -
    ((fun k : H₂ => f.toFun k.val * Ψ k) + F) g ∂(μ.comap (j₁))) = 0
  rw [integral_sub hΘint (hfΨ.add hInt)]
  simp only [Pi.add_apply]
  rw [integral_add hfΨ hInt, hΘeq, ← hFint, ← heq₀, ← heq₁, hz, sub_self]

end RankTwo

end Langlands.Shimura.KottwitzReal
