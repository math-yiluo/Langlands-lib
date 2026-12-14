import Langlands.Global.HermitianFiniteCutoff

/-! # Phase series with compact middle-coordinate restrictions -/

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

/-- Inside a compact open set, compact subsets admit compact open approximations
whose indicators eventually agree at each point. -/
theorem compactOpenApproximation {E : Type*} [TopologicalSpace E] [T2Space E]
    [SecondCountableTopology E] [LocallyCompactSpace E] [TotallyDisconnectedSpace E]
    {U K : Set E} (hc : IsCompact U) (ho : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ V : ℕ → Set E, (∀ n, IsCompact (V n) ∧ IsOpen (V n) ∧ V n ⊆ U) ∧
      ∀ x, ∀ᶠ n in atTop, x ∈ V n ↔ x ∈ K := by
  obtain ⟨W, hw, he⟩ := hk.isClosed.isGδ.eq_iInter_nat
  have h (n : ℕ) : ∃ V : Set E, IsCompact V ∧ IsOpen V ∧ V ⊆ U ∧ K ⊆ V ∧
      ∀ i ≤ n, V ⊆ W i := by
    let O := U ∩ ⋂ i ∈ Finset.range (n+1), W i
    have ho' : IsOpen O := ho.inter (isOpen_biInter_finset fun i _ => hw i)
    have hko : K ⊆ O := fun x hx => ⟨hs hx, mem_iInter₂.mpr fun i _ =>
      mem_iInter.mp (he ▸ hx : x ∈ ⋂ i, W i) i⟩
    choose V hv using fun z : K => isTopologicalBasis_isClopen.mem_nhds_iff.mp
      (ho'.mem_nhds (hko z.property))
    obtain ⟨s, ht⟩ := hk.elim_finite_subcover V (fun z => (hv z).1.2)
      fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, (hv ⟨x,hx⟩).2.1⟩
    have hm : (⋃ z ∈ s, V z) ⊆ O := iUnion₂_subset fun z _ => (hv z).2.2
    have hv' := s.finite_toSet.isClopen_biUnion (fun i _ => (hv i).1)
    exact ⟨_, hc.of_isClosed_subset hv'.1 (hm.trans inter_subset_left), hv'.2,
      hm.trans inter_subset_left, ht, fun i hi _ hx => mem_iInter₂.mp (hm hx).2 i
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩
  choose V hv using h
  refine ⟨V, fun n => ⟨(hv n).1, (hv n).2.1, (hv n).2.2.1⟩, fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact Eventually.of_forall fun n => iff_of_true ((hv n).2.2.2.1 hx) hx
  have hnx : ¬ ∀ i, x ∈ W i := fun h => hx (he.symm ▸ mem_iInter.mpr h)
  obtain ⟨i, hi⟩ := not_forall.mp hnx
  filter_upwards [eventually_ge_atTop i] with n hn
  exact iff_of_false (fun h => hi ((hv n).2.2.2.2 i hn h)) hx

/-- A real Schwartz test with a finite box restricted in the middle coordinate. -/
def middleFrameTest (U : AddSubgroup Bf) (K : Set Bf) (φ : SchwartzMap X ℂ) : Z → ℂ :=
  compactOpenFrameTest ((U : Set Bf) ×ˢ K ×ˢ (U : Set Bf)) φ

variable [Nontrivial B]

theorem IsFrameKernelLimit.integral_of_summable {ξ : Measure Z} {m : ℂ}
    (hl : IsFrameKernelLimit b σ a c ξ m)
    (hu : ∀ t : rationalLevels σ, t ≠ 0 → IsUnit (t : B))
    {f : Z → ℂ} (hc : Continuous f) (hs : HasCompactSupport f)
    (hf : HasSummableFramePhases b σ a f) :
    Integrable f ξ ∧ (∫ x, f x ∂ξ) = m * phaseIntegralSeries μ₀ Q f := by
  obtain ⟨k, hk, h⟩ := hl
  let : (atBot : Filter (LevelNeighborhood r)).NeBot := levelNeighborhood_neBot r
  let D := frameLevelDensity σ a c b f hf.1
  have hD := isFrameLevelDensity_of_summable σ a c b hu f hf.1 hf.2
  refine ⟨(h f hc hs).1, tendsto_nhds_unique (h f hc hs).2 ?_⟩
  rw [← frameLevelDensity_origin σ a c b hu f hf.1 hf.2]
  refine ((hk.tendsto D).const_mul m).congr fun i => congrArg (m * ·) ?_
  exact (frameKernelIntegral_eq_of_density σ a c b f D hD _ (hk.1 i).1 (hk.1 i).2.1).symm

private theorem integral_of_open_middle {ξ : Measure Z} {m : ℂ}
    (hl : IsFrameKernelLimit b σ a c ξ m)
    (hu : ∀ t : rationalLevels σ, t ≠ 0 → IsUnit (t : B)) (h : HasCompactOpenPhaseSums σ a b)
    (U : AddSubgroup Bf) (hc : IsCompact (U : Set Bf)) (ho : IsOpen (U : Set Bf))
    {K : Set Bf} (hk : IsCompact K) (hko : IsOpen K) (φ : SchwartzMap X ℂ)
    (hφ : HasCompactSupport φ) :
    let f := middleFrameTest U K φ
    HasSummableFramePhases b σ a f ∧ Integrable f ξ ∧
      (∫ x, f x ∂ξ) = m * phaseIntegralSeries μ₀ Q f := by
  let S := (U : Set Bf) ×ˢ K ×ˢ (U : Set Bf)
  have hs : IsCompact S := hc.prod (hk.prod hc)
  have hs' : IsOpen S := ho.prod (hko.prod ho)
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
compact restrictions on one of the two finite hyperbolic coordinates. -/
theorem IsFrameKernelLimit.integral_middle {ξ : Measure Z} {m : ℂ}
    (hl : IsFrameKernelLimit b σ a c ξ m)
    (hu : ∀ t : rationalLevels σ, t ≠ 0 → IsUnit (t : B)) (h : HasCompactOpenPhaseSums σ a b)
    (U : AddSubgroup Bf) (hc : IsCompact (U : Set Bf)) (ho : IsOpen (U : Set Bf))
    {K : Set Bf} (hk : IsCompact K) (hs : K ⊆ U) (φ : SchwartzMap X ℂ)
    (hφ : HasCompactSupport φ) :
    let f := middleFrameTest U K φ
    Integrable f ξ ∧ (∫ x, f x ∂ξ) = m * phaseIntegralSeries μ₀ Q f := by
  intro f
  obtain ⟨V,hv,ht⟩ := compactOpenApproximation hc ho hk hs
  let g := fun n => middleFrameTest U (V n) φ
  let F := middleFrameTest U U φ
  obtain ⟨hF,hF',-⟩ := integral_of_open_middle σ a c b hl hu h U hc ho hc ho φ hφ
  have hg (n : ℕ) := integral_of_open_middle σ a c b hl hu h U hc ho
    (hv n).1 (hv n).2.1 φ hφ
  have he : f = ((fun z : Z => z.2.2.1) ⁻¹' K).indicator F := by
    funext z
    by_cases hz : z.2.2.1 ∈ K
    · simp [f,F,middleFrameTest,compactOpenFrameTest,indicator,hz,hs hz]
    · simp [f,F,middleFrameTest,compactOpenFrameTest,indicator,hz]
  refine ⟨he.symm ▸ hF'.indicator ((measurable_fst.comp (measurable_snd.comp measurable_snd))
    hk.measurableSet), ?_⟩
  have hlim (z : Z) : Tendsto (fun n => g n z) atTop (𝓝 (f z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht z.2.2.1] with n hn
    simp [f,g,middleFrameTest,compactOpenFrameTest,indicator,hn]
  have hb (n : ℕ) (z : Z) : ‖g n z‖ ≤ ‖F z‖ := by
    by_cases hz : z.2.2.1 ∈ V n
    · simp [g,F,middleFrameTest,compactOpenFrameTest,indicator,hz,(hv n).2.2 hz]
    · simp [g,F,middleFrameTest,compactOpenFrameTest,indicator,hz]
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
    (Eventually.of_forall fun n => norm_framePhaseIntegral_finite_cutoff σ a b U hc
      (hv n).2.2 (hv n).2.1.measurableSet φ)
  refine tendsto_nhds_unique (h0 ξ hF' fun n => (hg n).2.1) ?_
  exact (((h0 μ₀ hF.1 fun n => (hg n).1.1).add h2).const_mul m).congr fun n => (hg n).2.2.symm

end Langlands.Global.WeilSiegel
