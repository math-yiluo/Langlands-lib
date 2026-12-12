import Langlands.Shimura.PEL.HarrisKottwitzCentralizerHaar
import Langlands.Shimura.PEL.HarrisMultiplierOneTrace
import Langlands.Shimura.PEL.HarrisPacketDecomposition

/-! # The trace restriction for the single-place rank-two Harris group -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Set Topology
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open ContinuousLinearMap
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
  {D : CentralSimpleUnitaryData E F A 2}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution 2 Φ}

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "H" => ↥(multiplier σ).ker
local notation "i₁" => harrisMultiplierOneInclusion D
local notation "s" => HarrisRankTwo.swapPoint D C

private local instance : MeasurableSpace (multiplier D.rationalInvolution).ker := borel _
private local instance : BorelSpace (multiplier D.rationalInvolution).ker := ⟨rfl⟩

private theorem rankTwoSwap_sq (hone : ∀ τ : E →+* ℝ, τ = C.distinguished) :
    (s) hone * (s) hone = 1 := by
  simpa only [HarrisRankTwo.swapPoint_inv] using mul_inv_cancel ((s) hone)

/-- Conjugation of the multiplier-one subgroup by the rank-two swap. -/
def harrisRankTwoMultiplierOneSwap (hone : ∀ τ : E →+* ℝ, τ = C.distinguished) : H ≃ₜ H := by
  let : Module.Finite ℚ A := D.finite_rat
  let c (g : H) : H := ⟨(s) hone * g.val * (s) hone, by
    change multiplier σ ((s) hone * g.val * (s) hone) = 1
    rw [map_mul, map_mul, HarrisRankTwo.swapPoint_multiplier, show multiplier σ g.val = 1 from g.prop]
    simp⟩
  have hc : Function.Involutive c := by
    intro g
    apply Subtype.ext
    change (s) hone * ((s) hone * g.val * (s) hone) * (s) hone = g.val
    calc
      _ = ((s) hone * (s) hone) * g.val * ((s) hone * (s) hone) := by simp only [mul_assoc]
      _ = _ := by rw [rankTwoSwap_sq hone, one_mul, mul_one]
  have hcont : Continuous c :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  exact ⟨⟨c, c, hc.leftInverse, hc.rightInverse⟩, hcont, hcont⟩

theorem coe_harrisRankTwoMultiplierOneSwap
    (hone : ∀ τ : E →+* ℝ, τ = C.distinguished) (g : H) :
    (harrisRankTwoMultiplierOneSwap hone g).val = (s) hone * g.val * (s) hone := rfl

private theorem harrisRankTwoMultiplierOneSwap_involutive
    (hone : ∀ τ : E →+* ℝ, τ = C.distinguished) :
    Function.Involutive (harrisRankTwoMultiplierOneSwap hone) :=
  (harrisRankTwoMultiplierOneSwap hone).left_inv

/-- The swap preserves the pullback of a norm-one Haar measure to the
multiplier-one subgroup. -/
theorem measurePreserving_harrisRankTwoMultiplierOneSwap
    (hone : ∀ τ : E →+* ℝ, τ = C.distinguished) (μ : Measure G₁) [μ.IsHaarMeasure] :
    MeasurePreserving (harrisRankTwoMultiplierOneSwap hone) (μ.comap (i₁)) (μ.comap (i₁)) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : IsMulRightInvariant μ := isMulRightInvariant_normOne D C μ
  let b : G₁ := ⟨(s) hone, by
    change (multiplier σ ((s) hone)) ^ 2 = 1
    rw [HarrisRankTwo.swapPoint_multiplier]
    simp⟩
  let c := harrisRankTwoMultiplierOneSwap hone
  let q := (Homeomorph.mulLeft b).trans (Homeomorph.mulRight b)
  have hq : MeasurePreserving q μ μ :=
    (measurePreserving_mul_right μ b).comp (measurePreserving_mul_left μ b)
  have hcomm (g : H) : (i₁) (c g) = q ((i₁) g) := Subtype.ext rfl
  have he := (isOpenEmbedding_harrisMultiplierOneInclusion D).measurableEmbedding
  refine ⟨c.continuous.measurable, Measure.ext fun t ht => ?_⟩
  rw [Measure.map_apply c.continuous.measurable ht, he.comap_apply, he.comap_apply]
  have hset : (i₁) '' (c ⁻¹' t) = q ⁻¹' ((i₁) '' t) := by
    ext x
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨c g, hg, hcomm g⟩
    · rintro ⟨g, hg, heq⟩
      have hcg : c (c g) = g := harrisRankTwoMultiplierOneSwap_involutive hone g
      refine ⟨c g, by rwa [mem_preimage, hcg], q.injective ?_⟩
      rw [← hcomm, hcg, heq]
  rw [hset, hq.measure_preimage ((he.measurableSet_image' ht).nullMeasurableSet)]

private theorem hasTrace_comp_homeomorph
    {X : Type*} {V : Type*} {W : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (c : X ≃ₜ X) (hc : Function.Involutive c) (ν : Measure X) (hν : MeasurePreserving c ν ν)
    {R₀ : X → V →L[ℂ] V} {R₁ : X → W →L[ℂ] W}
    (U : V →L[ℂ] W) (V' : W →L[ℂ] V) (hUV : U.comp V' = ContinuousLinearMap.id ℂ W)
    (hAct : ∀ g x, V' (R₁ g (U x)) = R₀ (c g) x)
    (f : X → ℂ) (z : ℂ) (hz : ClozelRealPlace.HasTrace R₁ ν f 1 z) :
    ClozelRealPlace.HasTrace R₀ ν (f ∘ c) 1 z := by
  rcases hz with ⟨B, hB, hz, hInt⟩
  have hcyc := operatorTraceCyclicity W V B V' U hB
  refine ⟨(V'.comp B).comp U, hcyc.1, ?_, ?_⟩
  · rw [hcyc.2.2, hUV, ContinuousLinearMap.comp_id, hz]
  · intro x
    simp only [one_apply_eq_self, Function.comp_apply] at hInt ⊢
    let F (g : X) := V' (f g • R₁ g (U x))
    have hF : Integrable F ν := V'.integrable_comp (hInt (U x)).1
    have he (g : X) : F (c g) = f (c g) • R₀ g x := by
      change V' (f (c g) • R₁ (c g) (U x)) = _
      rw [map_smul, hAct, hc g]
    constructor
    · exact ((hν.integrable_comp_emb c.measurableEmbedding).mpr hF).congr
        (Filter.Eventually.of_forall he)
    · have hvol := hν.integral_comp c.measurableEmbedding F
      simp_rw [he] at hvol
      change V' (B (U x)) = _
      rw [(hInt (U x)).2, ← V'.integral_comp_comm (hInt (U x)).1]
      exact hvol.symm

variable (P : RealRepresentation.{u,v,w,h} D C)
  (hone : ∀ τ : E →+* ℝ, τ = C.distinguished)
  {χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ}
  (hχ : HasCentralCharacter D.rationalInvolution P.linearAction χ)
  (hU : P.IsUnitaryOnNormOne)

private theorem harrisSummandTrace_swap
    (S₀ S₁ : Submodule ℂ P.finitePart.toSubmodule)
    (hK₀ : ∀ k x, x ∈ S₀ → P.compactAction k x ∈ S₀)
    (hL₀ : ∀ X x, x ∈ S₀ → P.lie X x ∈ S₀)
    (hK₁ : ∀ k x, x ∈ S₁ → P.compactAction k x ∈ S₁)
    (hL₁ : ∀ X x, x ∈ S₁ → P.lie X x ∈ S₁)
    (hSwap : ∀ x : P.Space, P.action ((s) hone) x ∈ harrisSummandClosure P S₁ ↔
      x ∈ harrisSummandClosure P S₀)
    (μ : Measure G₁) [μ.IsHaarMeasure] (f : H → ℂ) (z : ℂ) :
    let R₀ := harrisSummandAction P hU hχ S₀ hK₀ hL₀
    let R₁ := harrisSummandAction P hU hχ S₁ hK₁ hL₁
    letI : CompleteSpace (harrisSummandClosure P S₀) :=
      (S₀.map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure.completeSpace_coe
    letI : CompleteSpace (harrisSummandClosure P S₁) :=
      (S₁.map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure.completeSpace_coe
    ClozelRealPlace.HasTrace (fun g : H => R₁ g) (μ.comap (i₁)) f 1 z →
      ClozelRealPlace.HasTrace (fun g : H => R₀ g) (μ.comap (i₁))
        (f ∘ harrisRankTwoMultiplierOneSwap hone) 1 z := by
  intro R₀ R₁ hz
  let W₀ := harrisSummandClosure P S₀
  let W₁ := harrisSummandClosure P S₁
  let : CompleteSpace W₀ :=
    (S₀.map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure.completeSpace_coe
  let : CompleteSpace W₁ :=
    (S₁.map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure.completeSpace_coe
  have hInv (x : P.Space) : P.action ((s) hone) (P.action ((s) hone) x) = x := by
    rw [← mul_apply_eq_comp, ← map_mul, rankTwoSwap_sq hone, map_one, one_apply_eq_self]
  let U : W₀ →L[ℂ] W₁ :=
    ((P.action ((s) hone)).comp W₀.subtypeL).codRestrict W₁ fun x => (hSwap x).mpr x.prop
  let V' : W₁ →L[ℂ] W₀ :=
    ((P.action ((s) hone)).comp W₁.subtypeL).codRestrict W₀ fun x =>
      (hSwap (P.action ((s) hone) x)).mp (by rw [hInv]; exact x.prop)
  have hUV : U.comp V' = ContinuousLinearMap.id ℂ W₁ := by
    ext x
    exact hInv x
  have hAct (g : H) (x : W₀) :
      V' (R₁ g (U x)) = R₀ (harrisRankTwoMultiplierOneSwap hone g) x := by
    apply Subtype.ext
    change P.action ((s) hone) (P.action g.val (P.action ((s) hone) x.val)) =
      P.action (harrisRankTwoMultiplierOneSwap hone g).val x.val
    rw [coe_harrisRankTwoMultiplierOneSwap, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  exact hasTrace_comp_homeomorph _ (harrisRankTwoMultiplierOneSwap_involutive hone) _
    (measurePreserving_harrisRankTwoMultiplierOneSwap hone μ) U V' hUV hAct f z hz

/-- The multiplier-one restriction of a rank-two packet trace is the sum of the
traces of one irreducible summand on the test and on its swap-conjugated test. -/
def HarrisRankTwoTraceRestrictionStatement (μ : Measure G₁) [μ.IsHaarMeasure] : Prop :=
  ∃ (S : Submodule ℂ P.finitePart.toSubmodule)
    (hK : ∀ k x, x ∈ S → P.compactAction k x ∈ S)
    (hL : ∀ X x, x ∈ S → P.lie X x ∈ S),
    IsIrreducibleGKModule (restrictCompactAction P.compactAction S hK)
      (restrictLieAction P.lie S hL) ∧
      let R₀ := harrisSummandAction P hU hχ S hK hL
      letI : CompleteSpace (harrisSummandClosure P S) :=
        (S.map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure.completeSpace_coe
      ∀ (f : G → ℂ) (z : ℂ), P.HasTrace μ f z →
        (∀ g : G₁, multiplier σ g.val ≠ 1 → f g.val = 0) →
        ∃ z₀ z₁ : ℂ, z = z₀ + z₁ ∧
          ClozelRealPlace.HasTrace (fun g : H => R₀ g) (μ.comap (i₁))
            (fun g => f g.val) 1 z₀ ∧
          ClozelRealPlace.HasTrace (fun g : H => R₀ g) (μ.comap (i₁))
            ((fun g : H => f g.val) ∘ harrisRankTwoMultiplierOneSwap hone) 1 z₁

include hU hχ hone in
theorem harrisRankTwoTraceRestriction
    {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
    {W : Type a} [AddCommGroup W] [Module L W]
    (ρ : (AlgebraInvolution.baseChange σ L).AlgebraicRepresentation W)
    (hρ : IsIrreducibleCoefficient D ρ) (hinf : HasDualInfinitesimalCharacter D C ρ P)
    (μ : Measure G₁) [μ.IsHaarMeasure] (hdisc : P.IsDiscreteSeries μ) :
    HarrisRankTwoTraceRestrictionStatement P hone hχ hU μ := by
  obtain ⟨S, hK, hL, _, hirr, _, hOrth, hSwap⟩ :=
    harrisRankTwoSwappedSummands P hone hχ ρ hρ hinf ‹μ.IsHaarMeasure› hdisc
  let W (j : Fin 2) := harrisSummandClosure P (S j)
  let _ (j : Fin 2) : CompleteSpace (W j) :=
    ((S j).map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure.completeSpace_coe
  let R (j : Fin 2) := harrisSummandAction P hU hχ (S j) (hK j) (hL j)
  refine ⟨S 0, hK 0, hL 0, hirr 0, ?_⟩
  intro R₀ f z hz hf
  obtain ⟨z₀, z₁, heq, hz₀, hz₁⟩ := harrisMultiplierOneTraceSplit D C P μ f z hz hf (W 0)
  have hcompression (j : Fin 2) (g : H) :
      orthogonalCompression (W j) (P.action g.val) = R j g := by
    ext x
    exact subtype_orthogonalCompression_apply (W j) _ (fun x => (R j g x).prop) x
  change W 1 = (W 0)ᗮ at hOrth
  have hcomplement (U₀ : Submodule ℂ P.Space) [CompleteSpace U₀] (he : U₀ = (W 0)ᗮ) :
      ClozelRealPlace.HasTrace (fun g : H => orthogonalCompression U₀ (P.action g.val))
        (μ.comap (i₁)) (fun g => f g.val) 1 z₁ := by
    subst U₀
    exact hz₁
  have hz₁' := hcomplement (W 1) hOrth
  simp_rw [hcompression] at hz₀ hz₁'
  exact ⟨z₀, z₁, heq, hz₀,
    harrisSummandTrace_swap P hone hχ hU (S 0) (S 1) (hK 0) (hL 0) (hK 1) (hL 1)
      hSwap μ (fun g => f g.val) z₁ hz₁'⟩

end Langlands.Shimura.KottwitzReal
