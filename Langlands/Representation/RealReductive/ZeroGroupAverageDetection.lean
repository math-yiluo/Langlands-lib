import Langlands.Representation.RealReductive.ZeroGroupKernelTransfer
import Langlands.Representation.RealReductive.ZeroGroupSmoothingCutoffs

/-! # Detection by compact averages and exchange of integrals -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set Langlands.LinearLieGroup
open scoped ContDiff Langlands.RealReductive Topology

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v x

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]

local notation "j" => R.zeroGroupToAlgebra

/-- Smooth restricted kernels detect a continuous function at the identity. -/
theorem eq_zero_of_zeroKernel_integrals {F : R.zeroGroup → ℂ} (hF : Continuous F)
    (h : ∀ ψ, R.IsZeroKernel ψ → (∫ y, (ψ (j y) : ℂ) * F y ∂μ) = 0) : F 1 = 0 := by
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  by_contra hn
  let c := (F 1)⁻¹
  have hc : Continuous (fun y => (F y * c).re) := Complex.continuous_re.comp (hF.mul continuous_const)
  have hpos : 0 < (F 1 * c).re := by simp [c,hn]
  obtain ⟨K,hK,hK1⟩ := exists_compact_mem_nhds (1 : R.zeroGroup)
  have he : Topology.IsEmbedding j := Units.isOpenEmbedding_val.isEmbedding.comp
    R.isClosedEmbedding_zeroGroupToUnits.isEmbedding
  have hV : ∀ᶠ y in 𝓝 (1 : R.zeroGroup), y ∈ K ∧ 0 < (F y * c).re :=
    (show ∀ᶠ y in 𝓝 (1 : R.zeroGroup), y ∈ K from hK1).and (continuousAt_const.eventually_lt hc.continuousAt hpos)
  rw [he.nhds_eq_comap, Filter.eventually_comap, map_one] at hV
  have hU : {b : A | ∀ y, j y = b → y ∈ K ∧ 0 < (F y * c).re} ∈ 𝓝 (1 : A) := hV
  obtain ⟨ψ,hs,_,hd,hr,h1⟩ := exists_contDiff_tsupport_subset (n := ⊤) hU
  have hk : R.IsZeroKernel ψ := ⟨hd, hK.of_isClosed_subset
    ((isClosed_tsupport _).preimage R.continuous_zeroGroupToAlgebra) (fun y hy => (hs hy y rfl).1)⟩
  let w (y : R.zeroGroup) := (ψ (j y) : ℂ) * F y * c
  have hw : Continuous w := (hk.continuous.mul hF).mul continuous_const
  have hwc : HasCompactSupport w := (hk.compact.mul_right (f' := F)).mul_right (f' := fun _ => c)
  have hwcr : HasCompactSupport (fun y => (w y).re) := by
    refine HasCompactSupport.intro hwc fun y hy => ?_
    rw [image_eq_zero_of_notMem_tsupport hy, Complex.zero_re]
  have hwp (y : R.zeroGroup) : 0 ≤ (w y).re := by
    by_cases hy : j y ∈ tsupport ψ
    · simp only [w, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (hr ⟨j y,rfl⟩).1 (hs hy y rfl).2.le
    · simp [w, image_eq_zero_of_notMem_tsupport hy]
  have hw1 : (w 1).re ≠ 0 := by simpa [w,h1] using hpos.ne'
  have hp := (Complex.continuous_re.comp hw).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) hwcr hwp hw1
  change 0 < ∫ y, RCLike.re (w y) ∂μ at hp
  rw [integral_re (hw.integrable_of_hasCompactSupport hwc)] at hp
  have hw0 : (∫ y, w y ∂μ) = 0 := by
    unfold w
    rw [integral_mul_const, h ψ hk, zero_mul]
  simp [hw0] at hp

variable {X : Type x} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [SFinite ν] {d : R.IwasawaCoordinates} {f : R.zeroGroup → ℂ}
  {q : X → R.zeroGroup} {r : ℝ}

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem uniform_zeroTranslate (hI : R.IsInnerType) (hb : RapidXiDecay d f)
    (q : X → R.zeroGroup) (r : ℝ) {K : Set R.zeroGroup} (hK : IsCompact K) :
    ∃ B : ℝ, ∀ y ∈ K, ∀ x, ‖f (q x * y)‖ ≤ B * xiDecayWeight d r (q x) := by
  obtain ⟨B,_,hB⟩ := hb.compact_bound hI r (isCompact_singleton (x := (1 : G)))
    (hK.image (continuous_subtype_val : Continuous (fun y : R.zeroGroup => (y : G))))
  exact ⟨B, fun y hy x => hB (q x) _ (mem_singleton _) (mem_image_of_mem _ hy) (by rw [one_mul]; rfl)⟩

/-- Along a map with integrable spherical majorant, compact averages can be removed
from a vanishing integral. -/
theorem integral_eq_zero_of_zeroAverage (hI : R.IsInnerType) (hf : Continuous f)
    (hb : RapidXiDecay d f) (hq : Continuous q)
    (hi : Integrable (fun x => xiDecayWeight d r (q x)) ν)
    (h : ∀ ψ, R.IsZeroKernel ψ → (∫ x, zeroAverage μ f ψ (q x) ∂ν) = 0) :
    ∫ x, f (q x) ∂ν = 0 := by
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let F (y : R.zeroGroup) := ∫ x, f (q x * y) ∂ν
  have hc : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    obtain ⟨K,hK,hKy⟩ := exists_compact_mem_nhds y
    obtain ⟨B,hB⟩ := uniform_zeroTranslate hI hb q r hK
    exact continuousAt_of_dominated (F := fun z x => f (q x * z))
      (Eventually.of_forall fun z => (hf.comp (hq.mul continuous_const)).aestronglyMeasurable)
      ((show ∀ᶠ z in 𝓝 y, z ∈ K from hKy).mono fun z hz => Eventually.of_forall (hB z hz))
      (hi.const_mul B) (Eventually.of_forall fun x =>
        (hf.comp (continuous_const.mul continuous_id)).continuousAt)
  suffices F 1 = 0 by simpa only [F,mul_one] using this
  apply eq_zero_of_zeroKernel_integrals μ hc
  intro ψ hψ
  obtain ⟨B,hB⟩ := uniform_zeroTranslate hI hb q r hψ.2
  let w (y : R.zeroGroup) := (ψ (j y) : ℂ)
  let W (y : R.zeroGroup) (x : X) := w y * f (q x * y)
  have hiw : Integrable w μ := hψ.continuous.integrable_of_hasCompactSupport hψ.compact
  have hW : Continuous (Function.uncurry W) := (hψ.continuous.comp continuous_fst).mul
    (hf.comp ((hq.comp continuous_snd).mul continuous_fst))
  have hWi : Integrable (Function.uncurry W) (μ.prod ν) := by
    apply (hiw.norm.mul_prod (hi.const_mul B)).mono' hW.aestronglyMeasurable
    refine Eventually.of_forall fun ⟨y,x⟩ => ?_
    change ‖w y * f (q x * y)‖ ≤ ‖w y‖ * (B * xiDecayWeight d r (q x))
    rw [norm_mul]
    by_cases hy : j y ∈ tsupport ψ
    · exact mul_le_mul_of_nonneg_left (hB y hy x) (norm_nonneg _)
    · simp [w, image_eq_zero_of_notMem_tsupport hy]
  have he := integral_integral_swap (f := W) hWi
  simp only [W, integral_const_mul] at he
  exact he.trans (h ψ hψ)

end Langlands.RealReductive.RealReductiveGroup
