import Langlands.Global.HermitianPlaneSection

/-! # Kernel identities on finite Hermitian rectangles -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField Filter Topology Set
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
open Langlands.Automorphic.CuspidalWhittaker
variable {r d : ℕ}
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
    (a : rationalLevels σ) (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Z" => ((A × A × A) × (Bf × Bf × Bf))
local notation "μ₀" => frameHaar b
local notation "Q" => adelicFramePhase σ a
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology

local notation "Xf" => (Bf × Bf × Bf)
local notation "X" => (A × A × A)
private local instance : TotallyDisconnectedSpace Af := finiteAdeles_totallyDisconnectedSpace ℚ
private local instance : TotallyDisconnectedSpace Bf :=
  (finiteCoordinates (B := B)).symm.totallyDisconnectedSpace

omit [Module.Finite ℚ B] in
private theorem phase_split (t : symmetricFrequency σ) (v : X) (x y z : Bf) :
    (Q t (v,(x,y,z)))⁻¹ = (Q t (v,0))⁻¹ * ((Q t (0,(x,0,0)))⁻¹ * finitePlaneCharacter σ a t y z) := by
  simp only [finitePlaneCharacter, adelicFramePhase, frameTraceValue, framePair, Prod.fst_zero,
    Prod.snd_zero, map_zero, zero_mul, mul_zero, zero_add, add_zero]
  rw [← mul_inv, ← mul_inv, ← splitCharacter_add, ← splitCharacter_add]
  simp only [add_zero, zero_add, mul_add, map_add]


/-- A rectangle with first factor `T`, middle factor `K` and last factor `U`. -/
def planeRectangleTest (T K : Set Bf) (U : AddSubgroup Bf) (φ : SchwartzMap X ℂ) : Z → ℂ :=
  compactOpenFrameTest (T ×ˢ K ×ˢ (U : Set Bf)) φ

set_option maxHeartbeats 850000 in
/-- The factor containing the real integral and the Haar normalization is
independent of both varying finite sets. -/
theorem framePhaseIntegral_planeRectangle (ν : Measure Bf) [ν.IsAddHaarMeasure]
    (U : AddSubgroup Bf) (hU : IsCompact (U : Set Bf)) (φ : SchwartzMap X ℂ)
    (t : symmetricFrequency σ) :
    ∃ C : ℂ, ∀ T K : Set Bf, MeasurableSet T → MeasurableSet K →
      framePhaseIntegral b σ a (planeRectangleTest T K U φ) t = C *
        ((∫ x in T, (((Q t (0,(x,0,0)))⁻¹ : Circle) : ℂ) ∂ν) *
          ∫ w in K ×ˢ (U : Set Bf), (finitePlaneCharacter σ a t w.1 w.2 : ℂ) ∂ν.prod ν) := by
  let dx : Measure X := addHaar
  let : dx.IsAddHaarMeasure := inferInstanceAs (addHaar (G := X)).IsAddHaarMeasure
  let ρ := dx.prod (ν.prod (ν.prod ν))
  let : (ν.prod ν).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (ν.prod (ν.prod ν)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : ρ.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let F := fun v : X => φ v * (((Q t (v,0))⁻¹ : Circle) : ℂ)
  let G := fun x : Bf => (((Q t (0,(x,0,0)))⁻¹ : Circle) : ℂ)
  let H := fun w : Bf × Bf => (finitePlaneCharacter σ a t w.1 w.2 : ℂ)
  obtain ⟨k, hk⟩ : ∃ k : NNReal, μ₀ = k • ρ := ⟨_, isAddLeftInvariant_eq_smul μ₀ ρ⟩
  refine ⟨((k : ℝ) : ℂ) * ∫ v, F v ∂dx, ?_⟩
  intro T W ht hw
  have he :
      (∫ z, compactOpenFrameTest (T ×ˢ W ×ˢ (U : Set Bf)) φ z *
        (((Q t z)⁻¹ : Circle) : ℂ) ∂ρ) = (∫ v, F v ∂dx) *
        ((∫ x in T, G x ∂ν) * ∫ w in W ×ˢ (U : Set Bf), H w ∂ν.prod ν) := by
    rw [← setIntegral_prod_mul, ← integral_indicator (ht.prod (hw.prod hU.measurableSet)),
      ← integral_prod_mul]
    apply integral_congr_ae
    refine ae_of_all _ ?_
    rintro ⟨v,x,y,z⟩
    change compactOpenFrameTest _ φ (v,x,y,z) * _ = F v * _
    rw [phase_split]
    by_cases h : (x,y,z) ∈ T ×ˢ W ×ˢ (U : Set Bf)
    · simp only [compactOpenFrameTest, indicator_of_mem (show (v,x,y,z) ∈ Prod.snd ⁻¹'
        (T ×ˢ W ×ˢ (U : Set Bf)) from h),indicator_of_mem h, Function.comp_apply,
        F,G,H,Circle.coe_mul,mul_assoc]
    · simp [compactOpenFrameTest,h]
  unfold framePhaseIntegral planeRectangleTest
  rw [hk, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, he, mul_assoc]

/-- Shrinking the middle factor inside the lattice decreases the absolute
phase integral for any fixed measurable first factor. -/
theorem norm_framePhaseIntegral_planeRectangle (T : Set Bf) (ht : MeasurableSet T)
    (U : AddSubgroup Bf) (hU : IsCompact (U : Set Bf))
    {S : Set Bf} (hs : S ⊆ U) (hm : MeasurableSet S) (φ : SchwartzMap X ℂ)
    (t : symmetricFrequency σ) :
    ‖framePhaseIntegral b σ a (planeRectangleTest T S U φ) t‖ ≤
    ‖framePhaseIntegral b σ a (planeRectangleTest T U U φ) t‖ := by
  let ν : Measure Bf := addHaar
  let : ν.IsAddHaarMeasure := inferInstanceAs (addHaar (G := Bf)).IsAddHaarMeasure
  obtain ⟨C,he⟩ := framePhaseIntegral_planeRectangle σ a b ν U hU φ t
  have hc : Continuous (fun w : Bf × Bf => finitePlaneCharacter σ a t w.1 w.2) :=
    ((continuous_adelicFramePhase σ a t).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id'))).inv
  have hle := norm_integral_character_cutoff ν U hU _ hc (finitePlaneCharacter_add σ a t) hs
  rw [he T S ht hm,he T U ht hU.measurableSet,norm_mul,norm_mul,norm_mul,norm_mul]
  gcongr

variable [Nontrivial B]

private theorem integral_of_open_planeRectangle {ξ : Measure Z} {m : ℂ}
    (hl : IsFrameKernelLimit b σ a c ξ m)
    (hu : ∀ t : rationalLevels σ, t ≠ 0 → IsUnit (t : B)) (h : HasCompactOpenPhaseSums σ a b)
    {T : Set Bf} (htc : IsCompact T) (hto : IsOpen T)
    (U : AddSubgroup Bf) (hc : IsCompact (U : Set Bf)) (ho : IsOpen (U : Set Bf))
    {K : Set Bf} (hk : IsCompact K) (hko : IsOpen K) (φ : SchwartzMap X ℂ)
    (hφ : HasCompactSupport φ) :
    let f := planeRectangleTest T K U φ
    HasSummableFramePhases b σ a f ∧ Integrable f ξ ∧
      (∫ x, f x ∂ξ) = m * phaseIntegralSeries μ₀ Q f := by
  let S := T ×ˢ K ×ˢ (U : Set Bf)
  have hs : IsCompact S := htc.prod (hk.prod hc)
  have hs' : IsOpen S := hto.prod (hko.prod ho)
  have hcl : IsClopen S := ⟨hs.isClosed,hs'⟩
  have hf := h S hs hs' φ hφ
  refine ⟨hf, IsFrameKernelLimit.integral_of_summable σ a c b hl hu
    ((hcl.preimage continuous_snd).continuous_indicator (φ.continuous.comp continuous_fst)) ?_ hf⟩
  apply HasCompactSupport.of_support_subset_isCompact (hφ.isCompact.prod hs)
  intro z hz
  have hz' : z.2 ∈ S := by
    by_contra hn
    exact hz (indicator_of_notMem (show z ∉ Prod.snd ⁻¹' S from hn) _)
  refine ⟨subset_tsupport _ ?_, hz'⟩
  change (Prod.snd ⁻¹' S).indicator (φ ∘ Prod.fst) z ≠ 0 at hz
  rwa [indicator_of_mem (show z ∈ Prod.snd ⁻¹' S from hz')] at hz

set_option maxHeartbeats 950000 in
/-- The kernel identity extends from compact open finite factors to arbitrary
compact middle factors with independently varying compact open first factor. -/
theorem IsFrameKernelLimit.integral_planeRectangle {ξ : Measure Z} {m : ℂ}
    (hl : IsFrameKernelLimit b σ a c ξ m)
    (hu : ∀ t : rationalLevels σ, t ≠ 0 → IsUnit (t : B)) (h : HasCompactOpenPhaseSums σ a b)
    {T : Set Bf} (htc : IsCompact T) (hto : IsOpen T)
    (U : AddSubgroup Bf) (hc : IsCompact (U : Set Bf)) (ho : IsOpen (U : Set Bf))
    {K : Set Bf} (hk : IsCompact K) (hs : K ⊆ U) (φ : SchwartzMap X ℂ)
    (hφ : HasCompactSupport φ) :
    let f := planeRectangleTest T K U φ
    Integrable f ξ ∧ (∫ x, f x ∂ξ) = m * phaseIntegralSeries μ₀ Q f := by
  intro f
  obtain ⟨V,hv,ht⟩ := compactOpenApproximation hc ho hk hs
  let g := fun n => planeRectangleTest T (V n) U φ
  let F := planeRectangleTest T U U φ
  obtain ⟨hF,hF',-⟩ := integral_of_open_planeRectangle σ a c b hl hu h htc hto U hc ho hc ho φ hφ
  have hg (n : ℕ) := integral_of_open_planeRectangle σ a c b hl hu h htc hto U hc ho
    (hv n).1 (hv n).2.1 φ hφ
  have he : f = ((fun z : Z => z.2.2.1) ⁻¹' K).indicator F := by
    funext z
    by_cases hz : z.2.2.1 ∈ K
    · simp [f,F,planeRectangleTest,compactOpenFrameTest,indicator,hz,hs hz]
    · simp [f,F,planeRectangleTest,compactOpenFrameTest,indicator,hz]
  refine ⟨he.symm ▸ hF'.indicator ((measurable_fst.comp (measurable_snd.comp measurable_snd))
    hk.measurableSet), ?_⟩
  have hlim (z : Z) : Tendsto (fun n => g n z) atTop (𝓝 (f z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht z.2.2.1] with n hn
    simp [f,g,planeRectangleTest,compactOpenFrameTest,indicator,hn]
  have hb (n : ℕ) (z : Z) : ‖g n z‖ ≤ ‖F z‖ := by
    by_cases hz : z.2.2.1 ∈ V n
    · simp [g,F,planeRectangleTest,compactOpenFrameTest,indicator,hz,(hv n).2.2 hz]
    · simp [g,F,planeRectangleTest,compactOpenFrameTest,indicator,hz]
  have h0 (ρ : Measure Z) (hi : Integrable F ρ) (hi' : ∀ n, Integrable (g n) ρ) :
      Tendsto (fun n => ∫ z, g n z ∂ρ) atTop (𝓝 (∫ z, f z ∂ρ)) :=
    tendsto_integral_of_dominated_convergence _ (fun n => (hi' n).aestronglyMeasurable) hi.norm
      (fun n => ae_of_all _ (hb n)) (ae_of_all _ hlim)
  have h1 (t : symmetricFrequency σ) : Tendsto (fun n => framePhaseIntegral b σ a (g n) t)
      atTop (𝓝 (framePhaseIntegral b σ a f t)) := by
    let p := fun z => (((Q t z)⁻¹ : Circle) : ℂ)
    have hp : Continuous p := continuous_subtype_val.comp (continuous_adelicFramePhase σ a t).inv
    apply tendsto_integral_of_dominated_convergence _
      (fun n => (hg n).1.1.aestronglyMeasurable.mul hp.aestronglyMeasurable) hF.1.norm
    · exact fun n => ae_of_all _ fun z => by simpa [p] using hb n z
    · exact ae_of_all _ fun z => (hlim z).mul_const (p z)
  have h2 := tendsto_tsum_of_dominated_convergence hF.2.norm h1
    (Eventually.of_forall fun n => norm_framePhaseIntegral_planeRectangle σ a b T htc.measurableSet U hc
      (hv n).2.2 (hv n).2.1.measurableSet φ)
  refine tendsto_nhds_unique (h0 ξ hF' fun n => (hg n).2.1) ?_
  exact (((h0 μ₀ hF.1 fun n => (hg n).1.1).add h2).const_mul m).congr fun n => (hg n).2.2.symm

end Langlands.Global.WeilSiegel
