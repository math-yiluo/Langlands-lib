import Langlands.Covering.KazhdanPatterson.KPTraceSmoothTensor
import Langlands.Covering.KazhdanPatterson.KPTraceInsertionWord

/-! # Smooth finite test functions after ordered insertion -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.Topology HarmonicAnalysis Filter

variable {W : Type*} {X : W → Type*} [∀ i, MeasurableSpace (X i)] {Y : Type*} [Group Y]
  (ν : ∀ i, Measure (X i)) (j : ∀ i, X i → Y) (b : ∀ i, X i → ℂ)
  (l : List W) {k : Y → ℂ}

theorem kpTraceInsertWord.right_invariant (z : Y) (hz : ∀ y, k (y * z) = k y) :
    ∀ y, kpTraceInsertWord ν j b l k (y * z) = kpTraceInsertWord ν j b l k y := by
  induction l with
  | nil => exact hz
  | cons i l ih =>
    intro y
    change kpTraceInsert (ν i) (j i) (b i) (kpTraceInsertWord ν j b l k) (y * z) =
      kpTraceInsert (ν i) (j i) (b i) (kpTraceInsertWord ν j b l k) y
    apply integral_congr_ae
    filter_upwards with x
    rw [← mul_assoc, ih]

theorem kpTraceInsertWord.covariant (z : Y) (hc : z ∈ Subgroup.center Y) (a : ℂ)
    (hz : ∀ y, k (z * y) = a * k y) :
    ∀ y, kpTraceInsertWord ν j b l k (z * y) = a * kpTraceInsertWord ν j b l k y := by
  induction l with
  | nil => exact hz
  | cons i l ih =>
    intro y
    change kpTraceInsert (ν i) (j i) (b i) (kpTraceInsertWord ν j b l k) (z * y) =
      a * kpTraceInsert (ν i) (j i) (b i) (kpTraceInsertWord ν j b l k) y
    rw [kpTraceInsert, kpTraceInsert, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [← mul_assoc, Subgroup.mem_center_iff.mp hc, mul_assoc, ih, mul_left_comm]

variable [∀ i, TopologicalSpace (X i)] [∀ i, BorelSpace (X i)]
  [∀ i, IsFiniteMeasureOnCompacts (ν i)] [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y]
  {j : ∀ i, X i → Y} {b : ∀ i, X i → ℂ}
  (hj : ∀ i, Continuous (j i)) (hb : ∀ i, Continuous (b i)) (hB : ∀ i, HasCompactSupport (b i))

include hj hb hB in
theorem kpTraceInsertWord.schwartz (hk : IsLocallyConstant k) (hK : HasCompactSupport k) :
    IsLocallyConstant (kpTraceInsertWord ν j b l k) ∧ HasCompactSupport (kpTraceInsertWord ν j b l k) := by
  refine ⟨?_, (kpTraceInsertWord.test ν hj hb hB hk.continuous hK l).2⟩
  obtain ⟨N, ho, h1, hn⟩ := kpTrace_local_right_level hk hK
  intro s
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have h : (fun y => x⁻¹ * y) ⁻¹' N ∈ 𝓝 x :=
    (ho.preimage (continuous_const.mul continuous_id)).mem_nhds (by simpa using h1)
  refine mem_of_superset h fun y hy => ?_
  have e := kpTraceInsertWord.right_invariant ν j b l (x⁻¹ * y) (fun t => hn t _ hy) x
  rw [mul_inv_cancel_left] at e
  rw [Set.mem_preimage, e]
  exact hx

/-- The ordered insertion operator on Schwartz–Bruhat tests. -/
def kpJointInsertTest (k : SchwartzBruhat Y) : SchwartzBruhat Y :=
  ⟨kpTraceInsertWord ν j b l k,
    kpTraceInsertWord.schwartz ν l hj hb hB k.locallyConstant k.hasCompactSupport⟩

end Langlands.KazhdanPatterson
