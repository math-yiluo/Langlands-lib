import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.InductionSmoothing

/-! # Translation of continuous covariant functions -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Topology Filter Set
open scoped ContDiff

namespace Langlands.RealReductive.ParabolicPair

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- Left convolution with a smooth bump approximates a continuous covariant
function uniformly on any compact set. -/
theorem exists_smooth_norm_sub_le_of_covariant {F₀ : G → σ.Space} (hF₀ : Continuous F₀)
    (hcov : ∀ (g : G) (s : P.inducingSubgroup),
      F₀ (g * s) = P.inducingRep σ ν s⁻¹ (F₀ g))
    {C : Set G} (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : P.normalizedInductionSmooth σ ν, ∀ g ∈ C, ‖F.1 g - F₀ g‖ ≤ ε / 2 := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have _ := R.locallyCompactSpace
  have _ := R.secondCountableTopology
  have _ := R.t2Space
  let μ : Measure G := Measure.haar
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  have _ := moduleNormedRing_completeSpace 𝔸
  let ι : G → 𝔸 := fun g => (R.toUnits g : 𝔸)
  have hι : ∀ g h, ι (g * h) = ι g * ι h := fun g h => by simp [ι]
  have hι1 : ι 1 = 1 := by simp [ι]
  have hιc : Continuous ι := Units.continuous_val.comp R.isEmbedding.continuous
  have hιe : IsEmbedding ι := Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding
  have hV : ∀ᶠ y in 𝓝 (1 : G), ∀ k ∈ C,
      ‖F₀ (y⁻¹ * k) - F₀ k‖ < ε / 2 := by
    refine hC.eventually_forall_of_forall_eventually fun k _ => ?_
    have hc : Continuous fun p : G × G => ‖F₀ (p.1⁻¹ * p.2) - F₀ p.2‖ :=
      ((hF₀.comp (continuous_fst.inv.mul continuous_snd)).sub (hF₀.comp continuous_snd)).norm
    have h0 : ‖F₀ ((1 : G)⁻¹ * k) - F₀ k‖ < ε / 2 := by simpa using half_pos hε
    exact hc.continuousAt.eventually_lt continuousAt_const h0
  rw [hιe.nhds_eq_comap, Filter.eventually_comap, hι1] at hV
  -- a smooth bump at `1 ∈ 𝔸`
  have hs : {b : 𝔸 | ∀ y, ι y = b → ∀ k ∈ C,
      ‖F₀ (y⁻¹ * k) - F₀ k‖ < ε / 2} ∩ Metric.ball 1 (1 / 2) ∈ 𝓝 (1 : 𝔸) :=
    inter_mem hV (Metric.ball_mem_nhds _ (by norm_num))
  obtain ⟨φ, hφs, hφc, hφd, hφr, hφ1⟩ := exists_contDiff_tsupport_subset (n := ⊤) hs
  have hφ0 : ∀ a, 0 ≤ φ a := fun a => (hφr ⟨a, rfl⟩).1
  have hunit : tsupport φ ⊆ Set.range (Units.val : 𝔸ˣ → 𝔸) := by
    intro b hb
    have hb' : b ∈ Metric.ball (1 : 𝔸) 1 :=
      Metric.ball_subset_ball (by norm_num) (hφs hb).2
    have hu : IsUnit b := by
      by_contra h
      exact nonunits.subset_compl_ball h hb'
    exact ⟨hu.unit, hu.unit_spec⟩
  have hT : IsCompact (ι ⁻¹' tsupport φ) := R.isCompact_preimage_coe_toUnits hφc hunit
  set κ : G → ℝ := fun y => φ (ι y) with hκdef
  have hκc : Continuous κ := hφd.continuous.comp hιc
  have hκs : HasCompactSupport κ :=
    HasCompactSupport.intro hT fun y hy =>
      show φ (ι y) = 0 from image_eq_zero_of_notMem_tsupport hy
  have hκ0 : 0 ≤ κ := fun y => hφ0 _
  have hκ1 : κ 1 ≠ 0 := by
    show φ (ι 1) ≠ 0
    rw [hι1, hφ1]
    exact one_ne_zero
  have hcpos : 0 < ∫ y, κ y ∂μ :=
    hκc.integral_pos_of_hasCompactSupport_nonneg_nonzero hκs hκ0 hκ1
  set c := ∫ y, κ y ∂μ with hcdef
  -- the smoothing kernel and the smoothed function
  have hΘ : IsSmoothingKernel ι (fun p : 𝔸 × 𝔸 => c⁻¹ * φ (p.1 * p.2)) := by
    refine ⟨contDiff_const.mul (hφd.comp contDiff_mul), tsupport φ, isClosed_tsupport _, hT,
      fun p hp => ?_⟩
    exact subset_tsupport _ (right_ne_zero_of_mul hp)
  set F := kernelIntegral μ ι (fun p : 𝔸 × 𝔸 => c⁻¹ * φ (p.1 * p.2)) (fun z => F₀ z⁻¹)
    with hFdef
  have hFeq : ∀ g, F g = ∫ y, (c⁻¹ * κ y) • F₀ (y⁻¹ * g) ∂μ := fun g =>
    kernelIntegral_mul μ hι (fun a => c⁻¹ * φ a) F₀ g
  have hint : ∀ g, Integrable (fun y => (c⁻¹ * κ y) • F₀ (y⁻¹ * g)) μ := fun g =>
    ((continuous_const.mul hκc).smul (hF₀.comp (continuous_inv.mul continuous_const))
      ).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hT fun y hy => by
        have h0 : φ (ι y) = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [κ, h0])
  have hFcov : ∀ (g : G) (s : P.inducingSubgroup),
      F (g * s) = P.inducingRep σ ν s⁻¹ (F g) := by
    intro g s
    rw [hFeq, hFeq, ← (P.inducingRep σ ν s⁻¹).integral_comp_comm (hint g)]
    congr 1
    funext y
    rw [← mul_assoc, hcov, ContinuousLinearMap.map_smul_of_tower]
  have hγ : ∀ X : R.lieAlgebra, Continuous fun t : ℝ =>
      R.coverOneParameter (MonoidHom.id G) X (Multiplicative.ofAdd t) := fun X => by
    simp only [RealReductiveGroup.coverOneParameter, ParabolicPair.oneParameterLift_id_apply]
    exact R.continuous_exp.comp (continuous_id.smul continuous_const)
  have hγx : ∀ (X : R.lieAlgebra) (t : ℝ),
      ι (R.coverOneParameter (MonoidHom.id G) X (Multiplicative.ofAdd t)) =
        NormedSpace.exp (t • (X : 𝔸)) := fun X t => by
    simp only [ι, RealReductiveGroup.coverOneParameter, ParabolicPair.oneParameterLift_id_apply,
      RealReductiveGroup.coe_toUnits_exp]
    rfl
  have hsm : IsSmoothAlong (R.coverOneParameter (MonoidHom.id G)) F :=
    isSmoothAlong_kernelIntegral μ hι hιc hΘ (hF₀.comp continuous_inv) _
      (fun X => (X : 𝔸)) hγ hγx
  have hFmem : F ∈ P.normalizedInductionSmooth σ ν :=
    P.mem_normalizedInductionSmooth_of_covariant σ ν hsm hFcov
  refine ⟨⟨F, hFmem⟩, fun g hg => ?_⟩
  change ‖F g - F₀ g‖ ≤ ε / 2
  rw [hFeq]
  refine norm_integral_smul_sub_le μ (κ := fun y => c⁻¹ * κ y)
    (fun y => mul_nonneg (inv_nonneg.mpr hcpos.le) (hκ0 y))
    ((hκc.integrable_of_hasCompactSupport hκs).const_mul _) ?_ (hint g) fun y hy => ?_
  · rw [integral_const_mul, inv_mul_cancel₀ hcpos.ne']
  · have hφy : φ (ι y) ≠ 0 := right_ne_zero_of_mul hy
    exact ((hφs (subset_tsupport _ hφy)).1 y rfl g hg).le

local notation "K" => R.maximalCompact
local notation "μK" => R.maximalCompactHaar
local notation "V" => P.normalizedInductionSpace σ ν
local notation "LpK" => Lp σ.Space 2 μK

/-- Restriction to the maximal compact after left translation of a continuous function. -/
def continuousCompactTranslate (F : C(G, σ.Space)) (g : G) : C(K, σ.Space) :=
  ⟨fun k => F (g⁻¹ * (k : G)), F.continuous.comp (continuous_const.mul continuous_subtype_val)⟩

theorem continuous_continuousCompactTranslate (F : C(G, σ.Space)) :
    Continuous (P.continuousCompactTranslate σ F) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun q : G × K => F (q.1⁻¹ * q.2)
  exact F.continuous.comp (continuous_fst.inv.mul (continuous_subtype_val.comp continuous_snd))

/-- The \(L^2\) action on the restriction of a continuous covariant function
is the restriction of its left translate. -/
theorem toLp_continuousCompactTranslate (F : C(G, σ.Space))
    (hF : ∀ (g : G) (s : P.inducingSubgroup), F (g * s) = P.inducingRep σ ν s⁻¹ (F g))
    (f : V) (hf : ContinuousMap.toLp 2 μK ℂ (P.continuousCompactTranslate σ F 1) = (f : LpK))
    (g : G) :
    ContinuousMap.toLp 2 μK ℂ (P.continuousCompactTranslate σ F g) =
      (P.normalizedInductionRep σ ν g f : LpK) := by
  let T : V →L[ℂ] LpK := (V).subtypeL.comp (P.normalizedInductionRep σ ν g)
  let L : C(K, σ.Space) →L[ℂ] LpK := ContinuousMap.toLp 2 μK ℂ
  let E (A : P.normalizedInductionSmooth σ ν) : V × LpK :=
    (P.normalizedInductionEmbed σ ν A,
      P.normalizedInductionRestrict σ ν (P.normalizedInductionTranslation σ ν g A))
  let graph : Set (V × LpK) := {q | q.2 = T q.1}
  have hgClosed : IsClosed graph := isClosed_eq continuous_snd (T.continuous.comp continuous_fst)
  have hsub : Set.range E ⊆ graph := by
    rintro _ ⟨A, rfl⟩
    change (E A).2 = (P.normalizedInductionRep σ ν g (E A).1 : LpK)
    rw [show (E A).1 = P.normalizedInductionEmbed σ ν A from rfl, P.normalizedInductionRep_embed,
      P.coe_normalizedInductionEmbed]
  change (f, L (P.continuousCompactTranslate σ F g)) ∈ graph
  apply closure_minimal hsub hgClosed
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hK : IsCompact (K : Set G) := R.isMaximalCompact.1
  let C := (K : Set G) ∪ (fun k : G => g⁻¹ * k) '' (K : Set G)
  have hC : IsCompact C := hK.union (hK.image (continuous_const.mul continuous_id))
  obtain ⟨A, hA⟩ := P.exists_smooth_norm_sub_le_of_covariant σ ν F.continuous hF hC hε
  let Acont : C(G, σ.Space) := ⟨A.1, continuous_of_mem_normalizedInductionSmooth A.2⟩
  have hn : ‖L‖ ≤ 1 := (ContinuousMap.toLp_norm_le μK).trans (by simp [measureUnivNNReal])
  have hbound (d : G) (hd : ∀ k : K, d⁻¹ * (k : G) ∈ C) :
      dist (L (P.continuousCompactTranslate σ F d))
        (L (P.continuousCompactTranslate σ Acont d)) ≤ ε / 2 := by
    let b := P.continuousCompactTranslate σ F d - P.continuousCompactTranslate σ Acont d
    have hb : ‖b‖ ≤ ε / 2 := (ContinuousMap.norm_le _ (by positivity)).mpr fun k => by
      change ‖F (d⁻¹ * (k : G)) - A.1 (d⁻¹ * (k : G))‖ ≤ ε / 2
      rw [norm_sub_rev]
      exact hA _ (hd k)
    rw [dist_eq_norm, ← map_sub]
    have hprod := mul_le_mul hn hb (norm_nonneg b) zero_le_one
    exact (L.le_opNorm b).trans (by simpa only [one_mul] using hprod)
  refine ⟨E A, ⟨A, rfl⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  constructor
  · have h₁ := hbound 1 (fun k => Or.inl (by rw [inv_one, one_mul]; exact k.2))
    change dist (f : LpK) (P.normalizedInductionRestrict σ ν A) < ε
    have he : L (P.continuousCompactTranslate σ Acont 1) = P.normalizedInductionRestrict σ ν A := by
      apply congrArg L
      ext k
      change A.1 ((1 : G)⁻¹ * (k : G)) = A.1 k
      rw [inv_one, one_mul]
    change L (P.continuousCompactTranslate σ F 1) = (f : LpK) at hf
    rw [hf, he] at h₁
    exact h₁.trans_lt (half_lt_self hε)
  · have h₂ := hbound g (fun k => Or.inr ⟨k, k.2, rfl⟩)
    change dist (L (P.continuousCompactTranslate σ F g)) (E A).2 < ε
    exact h₂.trans_lt (half_lt_self hε)

end Langlands.RealReductive.ParabolicPair
