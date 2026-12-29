import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Analysis.Normed.Group.Ultra

/-! # Cancellation on disjoint ultrametric balls -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.Stationary

open MeasureTheory Set Metric Function TopologicalSpace

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → ℂ}

/-- A measure-preserving translation with nontrivial multiplier forces cancellation. -/
theorem cancel_translation (T : X ≃ᵐ X) (hT : ν.map T = ν) {s : Set X}
    (hs : MeasurableSet s) (hTs : T ⁻¹' s = s) {c : ℂ} (hc : c ≠ 1)
    (hf : ∀ p ∈ s, f (T p) = c * f p) : (∫ p in s, f p ∂ν) = 0 := by
  have heq := setIntegral_map_equiv (μ := ν) T f s
  rw [hT, hTs, setIntegral_congr_fun hs (show EqOn (fun p => f (T p)) (fun p => c * f p) s
    from fun p hp => hf p hp), integral_const_mul] at heq
  exact (mul_eq_zero.mp (show (1 - c) * (∫ p in s, f p ∂ν) = 0 by
    rw [sub_mul, one_mul, sub_eq_zero]; exact heq)).resolve_left (sub_ne_zero.mpr hc.symm)

variable [TopologicalSpace X] [SeparableSpace X] [BorelSpace X]
  {V : Type*} [MetricSpace V] [IsUltrametricDist V] {j : X → V}

/-- Excision by local cancellations. On the complement of `s`, assume each ball
pulled back by `j` stays in the complement and has constant positive radius there. -/
theorem localize (hj : Continuous j) (hf : Integrable f ν) (s : Set X) (hs : MeasurableSet s)
    (r : X → ℝ) (hr : ∀ p ∉ s, 0 < r p)
    (hstable : ∀ p ∉ s, ∀ q, dist (j q) (j p) ≤ r p → q ∉ s ∧ r q = r p)
    (hzero : ∀ p ∉ s, (∫ q in j ⁻¹' closedBall (j p) (r p), f q ∂ν) = 0) :
    (∫ p, f p ∂ν) = ∫ p in s, f p ∂ν := by
  let B := fun p => j ⁻¹' closedBall (j p) (r p)
  let S := B '' sᶜ
  have ho : ∀ b : S, IsOpen (b.val : Set X) := by
    rintro ⟨_, p, hp, rfl⟩
    exact (IsUltrametricDist.isOpen_closedBall _ (hr p hp).ne').preimage hj
  have hn : ∀ b : S, b.val.Nonempty := by
    rintro ⟨_, p, hp, rfl⟩
    exact ⟨p, mem_closedBall_self (hr p hp).le⟩
  have hd : Pairwise (Disjoint on (fun b : S => b.val)) := by
    intro b b' hne
    by_contra h
    obtain ⟨q, hq, hq'⟩ := not_disjoint_iff.mp h
    apply hne
    apply Subtype.ext
    have key : ∀ c : S, q ∈ c.val → c.val = B q := by
      rintro ⟨_, p, hp, rfl⟩ hqp
      change j q ∈ closedBall (j p) (r p) at hqp
      change B p = B q
      unfold B
      rw [(hstable p hp q hqp).2, IsUltrametricDist.closedBall_eq_of_mem hqp]
    exact (key b hq).trans (key b' hq').symm
  have : Countable S := hd.countable_of_isOpen_disjoint ho hn
  have hcov : sᶜ = ⋃ b : S, b.val := by
    ext p
    constructor
    · intro hp
      exact mem_iUnion.mpr ⟨⟨B p, p, hp, rfl⟩, mem_closedBall_self (hr p hp).le⟩
    · intro hp
      obtain ⟨⟨_, q, hq, rfl⟩, hpq⟩ := mem_iUnion.mp hp
      exact (hstable q hq p hpq).1
  have hz : (∫ p in sᶜ, f p ∂ν) = 0 := by
    rw [hcov, integral_iUnion (fun i => (ho i).measurableSet) hd hf.integrableOn]
    rw [← tsum_zero (α := ℂ) (β := S)]
    apply tsum_congr
    rintro ⟨_, p, hp, rfl⟩
    exact hzero p hp
  rw [← integral_add_compl hs hf, hz, add_zero]

end Langlands.Endoscopy.LieKernel.Stationary
