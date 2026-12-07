import Langlands.BaseChange.FiniteAlgebraUnits
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Ultra.Pi
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Analysis.Normed.Group.Ultra
import Langlands.HarmonicAnalysis.UnitConjugation.UnitHaarDensity

/-! # Unit Haar volume of small chart images with identity derivative -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory Measure Set
open scoped NNReal ENNReal Pointwise

variable {F : Type*} [NormedField F] [IsUltrametricDist F]
variable {C : Type*} [Ring C] [Algebra F C]
variable {ι : Type*} [Fintype ι]

omit [IsUltrametricDist F] in
/-- Multiplication is bounded in the sup norm of the coordinates of a basis. -/
theorem exists_norm_equivFun_mul_le (b : Module.Basis ι F C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u v : C,
      ‖b.equivFun (u * v)‖ ≤ M * ‖b.equivFun u‖ * ‖b.equivFun v‖ := by
  classical
  refine ⟨∑ i, ∑ j, ‖b.equivFun (b i * b j)‖, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun u v => ?_⟩
  have hmul : u * v = ∑ i, ∑ j, (b.equivFun u i * b.equivFun v j) • (b i * b j) := by
    conv_lhs => rw [← b.sum_equivFun u, ← b.sum_equivFun v]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm]
  have hle : ∀ i j, ‖(b.equivFun u i * b.equivFun v j) • b.equivFun (b i * b j)‖ ≤
      ‖b.equivFun u‖ * ‖b.equivFun v‖ * ‖b.equivFun (b i * b j)‖ := by
    intro i j
    rw [norm_smul, norm_mul]
    gcongr
    · exact norm_le_pi_norm (b.equivFun u) i
    · exact norm_le_pi_norm (b.equivFun v) j
  calc ‖b.equivFun (u * v)‖
      = ‖∑ i, ∑ j, (b.equivFun u i * b.equivFun v j) • b.equivFun (b i * b j)‖ := by
        rw [hmul]
        simp only [_root_.map_sum, map_smul]
    _ ≤ ∑ i, ∑ j, ‖b.equivFun u‖ * ‖b.equivFun v‖ * ‖b.equivFun (b i * b j)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hle i j)
    _ = _ := by
        simp_rw [← Finset.mul_sum]
        ring

/-- Left multiplication by `1 + u` preserves the coordinate norm when `u` is small. -/
theorem norm_equivFun_one_add_mul (b : Module.Basis ι F C) {M : ℝ}
    (hM : ∀ u v : C, ‖b.equivFun (u * v)‖ ≤ M * ‖b.equivFun u‖ * ‖b.equivFun v‖)
    {u : C} (hu : M * ‖b.equivFun u‖ < 1) (v : C) :
    ‖b.equivFun ((1 + u) * v)‖ = ‖b.equivFun v‖ := by
  rw [add_mul, one_mul, map_add]
  by_cases hv : b.equivFun v = 0
  · have hv0 : v = 0 := b.equivFun.injective (by rw [hv, map_zero])
    simp [hv0]
  · have hpos : 0 < ‖b.equivFun v‖ := norm_pos_iff.mpr hv
    have hlt : ‖b.equivFun (u * v)‖ < ‖b.equivFun v‖ :=
      (hM u v).trans_lt (by nlinarith)
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]

/-- An element `1 + u` with `u` small is a unit. -/
theorem isUnit_one_add_of_norm_equivFun (b : Module.Basis ι F C) {M : ℝ}
    (hM : ∀ u v : C, ‖b.equivFun (u * v)‖ ≤ M * ‖b.equivFun u‖ * ‖b.equivFun v‖)
    {u : C} (hu : M * ‖b.equivFun u‖ < 1) : IsUnit (1 + u) := by
  have : FiniteDimensional F C := Module.Finite.of_basis b
  have hinj : Function.Injective (Algebra.lmul F C (1 + u)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h := norm_equivFun_one_add_mul b hM hu v
    rw [show (1 + u) * v = 0 from hv, map_zero, norm_zero, eq_comm, norm_eq_zero] at h
    exact b.equivFun.injective (by rw [h, map_zero])
  have hunit : IsUnit (Algebra.lmul F C (1 + u)) :=
    (Module.End.isUnit_iff _).2 ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  exact Algebra.lmul_isUnit_iff.1 hunit

/-- The ultrametric inequality for differences. -/
theorem norm_sub_le_max_of_ultra {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]
  exact IsUltrametricDist.norm_add_le_max _ _

section Topology

variable [ProperSpace F]
variable [TopologicalSpace C] [IsModuleTopology F C]

omit [IsUltrametricDist F] [ProperSpace F] in
/-- The coordinate isomorphism of a basis is a homeomorphism for the module topology. -/
def basisHomeomorph (b : Module.Basis ι F C) : C ≃ₜ (ι → F) where
  toEquiv := b.equivFun.toEquiv
  continuous_toFun := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
  continuous_invFun := by
    have := IsModuleTopology.toContinuousAdd F C
    exact IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap

omit [IsUltrametricDist F] [ProperSpace F] in
theorem basisHomeomorph_apply (b : Module.Basis ι F C) (v : C) :
    basisHomeomorph b v = b.equivFun v := rfl

omit [IsUltrametricDist F] [ProperSpace F] in
/-- Coordinate boxes are closed. -/
theorem isClosed_coordinateBox (b : Module.Basis ι F C) (ρ : ℝ) :
    IsClosed {v : C | ‖b.equivFun v‖ ≤ ρ} :=
  isClosed_le ((continuous_norm.comp (basisHomeomorph b).continuous)) continuous_const

omit [IsUltrametricDist F] in
/-- Coordinate boxes are compact. -/
theorem isCompact_coordinateBox (b : Module.Basis ι F C) (ρ : ℝ) :
    IsCompact {v : C | ‖b.equivFun v‖ ≤ ρ} := by
  have h : {v : C | ‖b.equivFun v‖ ≤ ρ} =
      (basisHomeomorph b).symm '' Metric.closedBall (0 : ι → F) ρ := by
    ext v
    simp only [Set.mem_ofPred_eq, mem_image, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hv
      exact ⟨b.equivFun v, hv, (basisHomeomorph b).symm_apply_apply v⟩
    · rintro ⟨a, ha, rfl⟩
      change ‖basisHomeomorph b ((basisHomeomorph b).symm a)‖ ≤ ρ
      rwa [Homeomorph.apply_symm_apply]
  rw [h]
  exact (isCompact_closedBall _ _).image (basisHomeomorph b).symm.continuous

omit [IsUltrametricDist F] [ProperSpace F] in
/-- Coordinate boxes of positive radius are neighbourhoods of zero. -/
theorem coordinateBox_mem_nhds (b : Module.Basis ι F C) {ρ : ℝ} (hρ : 0 < ρ) :
    {v : C | ‖b.equivFun v‖ ≤ ρ} ∈ nhds (0 : C) := by
  have h : (basisHomeomorph b) ⁻¹' Metric.closedBall (0 : ι → F) ρ =
      {v : C | ‖b.equivFun v‖ ≤ ρ} := by
    ext v
    simp [basisHomeomorph_apply]
  rw [← h]
  exact (basisHomeomorph b).continuous.continuousAt.preimage_mem_nhds
    (by rw [basisHomeomorph_apply, map_zero]; exact Metric.closedBall_mem_nhds _ hρ)

end Topology

section Chart

variable [ProperSpace F]

/-- **Chart images.** Let `φ` fix `1` at `0` and have identity derivative in the strong sense
that `(φ v - φ w) - (v - w)` is bounded by `K · max(|v|, |w|) · |v - w|` in coordinates near
zero. Then for small `ρ`, the image under `φ` of the coordinate box of radius `ρ` is the
translate `1 + X_ρ` of that box. -/
theorem image_coordinateBox_eq (b : Module.Basis ι F C) (φ : C → C) (hφ0 : φ 0 = 1)
    {r : ℝ} {K : ℝ≥0}
    (hφ : ∀ v w : C, ‖b.equivFun v‖ ≤ r → ‖b.equivFun w‖ ≤ r →
      ‖b.equivFun ((φ v - φ w) - (v - w))‖ ≤
        K * max ‖b.equivFun v‖ ‖b.equivFun w‖ * ‖b.equivFun (v - w)‖)
    {ρ : ℝ} (hρr : ρ ≤ r) (hKρ : K * ρ ≤ 2⁻¹) :
    φ '' {v : C | ‖b.equivFun v‖ ≤ ρ} = {c : C | ‖b.equivFun (c - 1)‖ ≤ ρ} := by
  set e := b.equivFun
  -- the quadratic deviation at zero
  have hdev : ∀ v : C, ‖e v‖ ≤ ρ → ‖e ((φ v - 1) - v)‖ ≤ ‖e v‖ := by
    intro v hv
    have h := hφ v 0 (hv.trans hρr) (by simpa using (norm_nonneg (e v)).trans (hv.trans hρr))
    rw [hφ0, sub_zero, map_zero, norm_zero, max_eq_left (norm_nonneg _)] at h
    refine h.trans ?_
    have hK : (K : ℝ) * ‖e v‖ ≤ 1 := by
      have : (K : ℝ) * ‖e v‖ ≤ K * ρ := mul_le_mul_of_nonneg_left hv K.2
      linarith
    nlinarith [norm_nonneg (e v)]
  ext c
  simp only [mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h : φ v - 1 = v + ((φ v - 1) - v) := by abel
    rw [h, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hv ((hdev v hv).trans hv))
  · intro hc
    -- Banach fixed point for `a ↦ e (c - φ (e⁻¹ a)) + a` on the closed ball of radius `ρ`.
    set s : Set (ι → F) := Metric.closedBall 0 ρ
    let T : (ι → F) → (ι → F) := fun a => e (c - φ (e.symm a)) + a
    have hT : ∀ a, T a = e (c - 1) - e ((φ (e.symm a) - 1) - e.symm a) := by
      intro a
      simp only [T, map_sub, LinearEquiv.apply_symm_apply]
      abel
    have hmaps : MapsTo T s s := by
      intro a ha
      have ha' : ‖e (e.symm a)‖ ≤ ρ := by
        rw [LinearEquiv.apply_symm_apply]; simpa [s] using ha
      simp only [s, Metric.mem_closedBall, dist_zero_right]
      rw [hT]
      refine (norm_sub_le_max_of_ultra _ _).trans (max_le hc ?_)
      exact (hdev _ ha').trans ha'
    have hρ0 : 0 ≤ ρ := by
      exact (norm_nonneg _).trans hc
    have hlip : ∀ a a', a ∈ s → a' ∈ s → dist (T a) (T a') ≤ 2⁻¹ * dist a a' := by
      intro a a' ha ha'
      simp only [s, Metric.mem_closedBall, dist_zero_right] at ha ha'
      have h1 : ‖e (e.symm a)‖ ≤ ρ := by rw [LinearEquiv.apply_symm_apply]; exact ha
      have h2 : ‖e (e.symm a')‖ ≤ ρ := by rw [LinearEquiv.apply_symm_apply]; exact ha'
      have hdiff : T a - T a' = -e ((φ (e.symm a) - φ (e.symm a')) - (e.symm a - e.symm a')) := by
        simp only [T, map_sub, LinearEquiv.apply_symm_apply]
        abel
      rw [dist_eq_norm, hdiff, norm_neg, dist_eq_norm]
      refine (hφ _ _ (h1.trans hρr) (h2.trans hρr)).trans ?_
      simp only [map_sub, LinearEquiv.apply_symm_apply]
      have hmax : max ‖a‖ ‖a'‖ ≤ ρ := max_le ha ha'
      have : (K : ℝ) * max ‖a‖ ‖a'‖ ≤ 2⁻¹ :=
        (mul_le_mul_of_nonneg_left hmax K.2).trans hKρ
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    have hcontr : ContractingWith (2⁻¹ : ℝ≥0) (hmaps.restrict T s s) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a a' => ?_⟩
      have := hlip a a' a.2 a'.2
      simpa [Subtype.dist_eq, MapsTo.val_restrict_apply] using this
    have hcomplete : IsComplete s := Metric.isClosed_closedBall.isComplete
    have h0 : (0 : ι → F) ∈ s := Metric.mem_closedBall_self hρ0
    obtain ⟨y, hy, hfix, -⟩ := hcontr.exists_fixedPoint' hcomplete hmaps h0 (edist_ne_top _ _)
    refine ⟨e.symm y, ?_, ?_⟩
    · rw [LinearEquiv.apply_symm_apply]; simpa [s] using hy
    · have h := hfix
      simp only [Function.IsFixedPt, T, add_eq_right] at h
      have h' : c - φ (e.symm y) = 0 := e.injective (by rw [h, map_zero])
      exact (sub_eq_zero.1 h').symm

end Chart

section Measure

variable [ProperSpace F]
variable [TopologicalSpace C] [IsTopologicalRing C] [LocallyCompactSpace C]
  [IsModuleTopology F C] [MeasurableSpace C] [BorelSpace C]
  [MeasurableSpace Cˣ] [BorelSpace Cˣ]

omit [IsUltrametricDist F] [ProperSpace F] [IsModuleTopology F C] [BorelSpace C]
  [BorelSpace Cˣ] in
variable (C) in
/-- The Haar measure on the units of `C` attached to an additive Haar measure `μ` on `C`: the
restriction of `μ` to the units, weighted by the inverse of the left-multiplication modulus
`distribHaarChar C`. -/
def unitHaarOfAdditive (μ : Measure C) : Measure Cˣ :=
  (μ.comap Units.val).withDensity fun g : Cˣ => ((distribHaarChar C g : ℝ≥0) : ℝ≥0∞)⁻¹

omit [MeasurableSpace Cˣ] [BorelSpace Cˣ] in
/-- Units close to `1` in coordinates have trivial left-multiplication modulus. -/
theorem distribHaarChar_eq_one_of_norm_equivFun (b : Module.Basis ι F C) {M : ℝ}
    (hM : ∀ u v : C, ‖b.equivFun (u * v)‖ ≤ M * ‖b.equivFun u‖ * ‖b.equivFun v‖)
    (g : Cˣ) (hg : M * ‖b.equivFun ((g : C) - 1)‖ < 1) : distribHaarChar C g = 1 := by
  have : SecondCountableTopology C := (basisHomeomorph b).isEmbedding.secondCountableTopology
  set μ := (addHaar : Measure C)
  set Λ : Set C := {v : C | ‖b.equivFun v‖ ≤ 1}
  have hiso : ∀ v : C, ‖b.equivFun ((g : C) * v)‖ = ‖b.equivFun v‖ := by
    intro v
    have h := norm_equivFun_one_add_mul b hM hg v
    rwa [add_sub_cancel] at h
  have hΛ : g • Λ = Λ := by
    ext w
    simp only [Λ, Set.mem_smul_set, Set.mem_ofPred_eq, Units.smul_def, smul_eq_mul]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rwa [hiso]
    · intro hw
      refine ⟨((g⁻¹ : Cˣ) : C) * w, ?_, ?_⟩
      · have h := hiso (((g⁻¹ : Cˣ) : C) * w)
        rw [← mul_assoc, Units.mul_inv, one_mul] at h
        rw [← h]; exact hw
      · rw [← mul_assoc, Units.mul_inv, one_mul]
  have hΛ0 : μ Λ ≠ 0 :=
    (measure_pos_of_mem_nhds μ (coordinateBox_mem_nhds b one_pos)).ne'
  have hΛtop : μ Λ ≠ ∞ := (isCompact_coordinateBox b 1).measure_ne_top
  apply distribHaarChar_eq_of_measure_smul_eq_mul (μ := μ) hΛ0 hΛtop
  rw [hΛ, ENNReal.coe_one, one_mul]

/-- **Unit Haar volume of a chart image.** Let `C` be a finite-dimensional algebra over a proper
ultrametric field `F`, with a basis `b`, and let `μ` be an additive Haar measure on `C`. Let `φ`
be a chart with `φ 0 = 1` and identity derivative in the sense of `image_coordinateBox_eq`. Then
for all sufficiently small `ρ > 0`, every point of `φ` on the coordinate box `X_ρ` is a unit, and
the unit Haar measure `(μ.comap Units.val).withDensity (distribHaarChar C)⁻¹` of the set of these
units equals `μ X_ρ`. -/
theorem exists_unitMeasure_chartImage_eq (b : Module.Basis ι F C) (μ : Measure C)
    [μ.IsAddHaarMeasure] (φ : C → C) (hφ0 : φ 0 = 1) {r : ℝ} (hr : 0 < r) {K : ℝ≥0}
    (hφ : ∀ v w : C, ‖b.equivFun v‖ ≤ r → ‖b.equivFun w‖ ≤ r →
      ‖b.equivFun ((φ v - φ w) - (v - w))‖ ≤
        K * max ‖b.equivFun v‖ ‖b.equivFun w‖ * ‖b.equivFun (v - w)‖) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      (∀ v : C, ‖b.equivFun v‖ ≤ ρ → IsUnit (φ v)) ∧
      unitHaarOfAdditive C μ {g : Cˣ | ∃ v : C, ‖b.equivFun v‖ ≤ ρ ∧ φ v = g} =
        μ {v : C | ‖b.equivFun v‖ ≤ ρ} := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_equivFun_mul_le b
  refine ⟨min r (2⁻¹ / ((K : ℝ) + M + 1)), lt_min hr (by positivity), fun ρ hρ hρr₀ => ?_⟩
  have hρr : ρ ≤ r := hρr₀.trans (min_le_left _ _)
  have hρs : ρ ≤ 2⁻¹ / ((K : ℝ) + M + 1) := hρr₀.trans (min_le_right _ _)
  have hden : 0 < (K : ℝ) + M + 1 := by positivity
  have hsum : ((K : ℝ) + M + 1) * ρ ≤ 2⁻¹ := by
    rw [le_div_iff₀ hden] at hρs; linarith
  have hKρ : (K : ℝ) * ρ ≤ 2⁻¹ := by nlinarith [K.2]
  have hMρ : M * ρ < 1 := by
    have h1 : 0 ≤ (K : ℝ) * ρ := mul_nonneg K.coe_nonneg hρ.le
    have h2 : ((K : ℝ) + M + 1) * ρ = K * ρ + M * ρ + ρ := by ring
    linarith
  have himage := image_coordinateBox_eq b φ hφ0 hφ hρr hKρ
  -- small translates of `1` are units
  have hsmall : ∀ c : C, ‖b.equivFun (c - 1)‖ ≤ ρ → M * ‖b.equivFun (c - 1)‖ < 1 :=
    fun c hc => (mul_le_mul_of_nonneg_left hc hM0).trans_lt hMρ
  have hunitc : ∀ c : C, ‖b.equivFun (c - 1)‖ ≤ ρ → IsUnit c := by
    intro c hc
    have h := isUnit_one_add_of_norm_equivFun b hM (hsmall c hc)
    rwa [add_sub_cancel] at h
  have : Module.Finite F C := Module.Finite.of_basis b
  refine ⟨fun v hv => hunitc _ ?_, ?_⟩
  · have : φ v ∈ φ '' {v : C | ‖b.equivFun v‖ ≤ ρ} := mem_image_of_mem φ hv
    rw [himage] at this
    exact this
  · have hval := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := C)
    have hj := hval.measurableEmbedding
    set S : Set Cˣ := {g : Cˣ | ∃ v : C, ‖b.equivFun v‖ ≤ ρ ∧ φ v = g}
    have hS : S = Units.val ⁻¹' {c : C | ‖b.equivFun (c - 1)‖ ≤ ρ} := by
      ext g
      have h := Set.ext_iff.1 himage (g : C)
      simpa only [S, mem_image, Set.mem_ofPred_eq, mem_preimage] using h
    have hclosed : IsClosed {c : C | ‖b.equivFun (c - 1)‖ ≤ ρ} := by
      exact (isClosed_coordinateBox b ρ).preimage
        (continuous_id.sub (continuous_const (y := (1 : C))))
    have hSm : MeasurableSet S := by
      rw [hS]; exact (hclosed.preimage Units.continuous_val).measurableSet
    rw [unitHaarOfAdditive, withDensity_apply _ hSm]
    have hone : ∀ g ∈ S, ((distribHaarChar C g : ℝ≥0) : ℝ≥0∞)⁻¹ = 1 := by
      intro g hg
      rw [hS] at hg
      rw [distribHaarChar_eq_one_of_norm_equivFun b hM g (hsmall _ hg), ENNReal.coe_one,
        inv_one]
    rw [setLIntegral_congr_fun hSm hone, setLIntegral_one, hj.comap_apply]
    have himg : Units.val '' S = (fun h : C => (-1 : C) + h) ⁻¹' {v : C | ‖b.equivFun v‖ ≤ ρ} := by
      ext c
      simp only [mem_image, mem_preimage, Set.mem_ofPred_eq, hS]
      constructor
      · rintro ⟨g, hg, rfl⟩
        rwa [neg_add_eq_sub]
      · intro hc
        rw [neg_add_eq_sub] at hc
        exact ⟨(hunitc c hc).unit, hc, rfl⟩
    rw [himg, measure_preimage_add]

/-- **Normalization by a chart image.** In the setting of `exists_unitMeasure_chartImage_eq`, for
all sufficiently small `ρ > 0`, every left invariant measure `ν` on `Cˣ` that is finite on compact
sets is the multiple `ν(S_ρ) / μ(X_ρ)` of the unit Haar measure
`(μ.comap Units.val).withDensity (distribHaarChar C)⁻¹`, where `X_ρ` is the coordinate box of
radius `ρ` and `S_ρ` the set of units `φ v` with `v ∈ X_ρ`. -/
theorem exists_eq_smul_unitMeasure (b : Module.Basis ι F C) (μ : Measure C)
    [μ.IsAddHaarMeasure] (φ : C → C) (hφ0 : φ 0 = 1) {r : ℝ} (hr : 0 < r) {K : ℝ≥0}
    (hφ : ∀ v w : C, ‖b.equivFun v‖ ≤ r → ‖b.equivFun w‖ ≤ r →
      ‖b.equivFun ((φ v - φ w) - (v - w))‖ ≤
        K * max ‖b.equivFun v‖ ‖b.equivFun w‖ * ‖b.equivFun (v - w)‖) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      ∀ (ν : Measure Cˣ) [IsFiniteMeasureOnCompacts ν] [ν.IsMulLeftInvariant],
        ν = (ν {g : Cˣ | ∃ v : C, ‖b.equivFun v‖ ≤ ρ ∧ φ v = g} /
            μ {v : C | ‖b.equivFun v‖ ≤ ρ}) • unitHaarOfAdditive C μ := by
  obtain ⟨r₀, hr₀, h⟩ := exists_unitMeasure_chartImage_eq b μ φ hφ0 hr hφ
  refine ⟨r₀, hr₀, fun ρ hρ hρr ν _ _ => ?_⟩
  obtain ⟨-, hvol⟩ := h ρ hρ hρr
  have : Module.Finite F C := Module.Finite.of_basis b
  have hval := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := C)
  have : T2Space C := (basisHomeomorph b).isEmbedding.t2Space
  have : LocallyCompactSpace Cˣ := hval.locallyCompactSpace
  have : T2Space Cˣ := hval.isEmbedding.t2Space
  have : SecondCountableTopology C := (basisHomeomorph b).isEmbedding.secondCountableTopology
  have : SecondCountableTopology Cˣ := hval.isEmbedding.secondCountableTopology
  have : TotallyDisconnectedSpace C := (basisHomeomorph b).symm.totallyDisconnectedSpace
  have : TotallyDisconnectedSpace Cˣ :=
    hval.isEmbedding.toHomeomorph.symm.totallyDisconnectedSpace
  obtain ⟨w, -, hw, hH⟩ := unitHaarDensity hval μ
  set η := unitHaarOfAdditive C μ
  have hηw : η = (μ.comap Units.val).withDensity (fun g => (w g : ℝ≥0∞)) := by
    simp only [η, unitHaarOfAdditive, hw]
  have : η.IsHaarMeasure := hηw ▸ hH
  set S : Set Cˣ := {g : Cˣ | ∃ v : C, ‖b.equivFun v‖ ≤ ρ ∧ φ v = g}
  set X : Set C := {v : C | ‖b.equivFun v‖ ≤ ρ}
  have hX0 : μ X ≠ 0 := (measure_pos_of_mem_nhds μ (coordinateBox_mem_nhds b hρ)).ne'
  have hXtop : μ X ≠ ∞ := (isCompact_coordinateBox b ρ).measure_ne_top
  have hc := isMulLeftInvariant_eq_smul ν η
  have hνS : ν S = (haarScalarFactor ν η : ℝ≥0∞) * μ X := by
    conv_lhs => rw [hc]
    rw [Measure.smul_apply, hvol, ENNReal.smul_def, smul_eq_mul]
  rw [hνS, ENNReal.mul_div_cancel_right hX0 hXtop]
  conv_lhs => rw [hc]
  rfl

end Measure

end Langlands.HarmonicAnalysis.UnitConjugation
