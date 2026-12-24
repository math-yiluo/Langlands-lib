import Langlands.Endoscopy.GeometricTransfer.ChamberLifts
import Langlands.Endoscopy.GeometricTransfer.ChamberMultiplier

/-! # Local representatives by simultaneous cutoff on the regular chambers -/

noncomputable section
open Set Filter Topology TopologicalSpace
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchOrbital.Chamber
open RayJet
universe u v w
variable {A : ArchOrbital.{u,v,w}} {D : Type} (charts : D → A.Chamber)
  {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] (P : E →L[ℂ] A.Q)
  (L : Filter A.tests.Index)

/-- Regular chart regions on which the orbital evaluations can be cut off
simultaneously. The stage topology is controlled by the suprema of derivatives
on these regions. -/
structure Patches where
  region : ∀ d, Set (charts d).E
  isOpen : ∀ d, IsOpen (region d)
  index : ∀ d, (charts d).E → A.tests.Index
  agrees : ∀ x d, ∀ᶠ z in 𝓝[region d] 0,
    A.tests.eval (index d z) x = (charts d).extend x z
  detects : ∀ x y, (∀ d, ∀ᶠ z in 𝓝[region d] 0,
    A.tests.eval (index d z) x = A.tests.eval (index d z) y) →
    ∀ᶠ i in L, A.tests.eval i x = A.tests.eval i y
  χ : ∀ d, ℝ → (charts d).E → ℂ
  loss : D → ℕ → ℕ
  shrinking : ∀ d, Shrinking (χ d) (loss d)
  multiply : ∀ x : A.Q, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y : E,
    ∀ d z, z ∈ region d → A.tests.eval (index d z) (P y) = χ d t z * A.tests.eval (index d z) x
  control : ∀ U ∈ 𝓝 (0 : E), ∃ (N : ℕ) (ε : ℝ), 0 < ε ∧ ∀ y : E,
    (∀ d n, n ≤ N → ∀ z ∈ region d,
      ‖iteratedFDeriv ℝ n (fun a => A.tests.eval (index d a) (P y)) z‖ < ε) → y ∈ U

namespace Patches
variable {charts P L} (R : Patches charts P L) [Finite D]

theorem representatives (x : A.Q) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y : E, (∀ᶠ i in L, A.tests.eval i (P y) = A.tests.eval i x) ∧
      ∀ d z, z ∈ R.region d →
        A.tests.eval (R.index d z) (P y) = R.χ d t z * (charts d).extend x z := by
  have hball : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ d, ∀ z ∈ R.region d, ‖z‖ ≤ t →
      A.tests.eval (R.index d z) x = (charts d).extend x z := by
    apply eventually_all.mpr
    intro d
    obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (R.agrees x d))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with t ht z hz hzt
    exact hs (show z ∈ Metric.ball 0 δ by simpa using lt_of_le_of_lt hzt ht) hz
  filter_upwards [R.multiply x, hball, self_mem_nhdsWithin] with t hm hb ht
  obtain ⟨y, hy⟩ := hm
  refine ⟨y, R.detects _ _ ?_, ?_⟩
  · intro d
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds ((R.shrinking d).one t ht)] with z hz hχ
    rw [hy d z hz, hχ, one_mul]
  · intro d z hz
    rw [hy d z hz]
    by_cases hzt : ‖z‖ ≤ t
    · rw [hb d z hz hzt]
    · rw [(R.shrinking d).off t ht z (lt_of_not_ge hzt), zero_mul, zero_mul]

/-- A single Taylor order covering every chart and every derivative up to `N`. -/
def order (N : ℕ) : ℕ := by
  classical
  letI := Fintype.ofFinite D
  exact Finset.univ.sup fun d => (Finset.range (N + 1)).sup (cutoffOrder (R.loss d))

theorem le_order (d : D) {n N : ℕ} (hn : n ≤ N) : cutoffOrder (R.loss d) n ≤ R.order N := by
  classical
  let _ := Fintype.ofFinite D
  exact (Finset.le_sup (f := cutoffOrder (R.loss d))
    (show n ∈ Finset.range (N + 1) by simp [hn])).trans
      (Finset.le_sup (f := fun e => (Finset.range (N + 1)).sup (cutoffOrder (R.loss e)))
        (Finset.mem_univ d))

theorem small (x : A.Q) (N : ℕ) (flat : ∀ d, FlatThrough ((charts d).extend x) (R.order N))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ d n, n ≤ N → ∀ z : (charts d).E,
      ‖iteratedFDeriv ℝ n (fun a => R.χ d t a * (charts d).extend x a) z‖ < ε := by
  apply eventually_all.mpr
  intro d
  simp only [← Finset.mem_Iic, eventually_all_finset]
  intro n hn
  exact (R.shrinking d).small ((charts d).smooth x) (flat d) (R.le_order d
    (Finset.mem_Iic.mp hn)) ε hε

include R in
theorem stage : Stage charts P L where
  covers x := by
    obtain ⟨_, y, hy, _⟩ := (R.representatives x).exists
    exact ⟨y, hy⟩
  shrink U hU := by
    obtain ⟨N, ε, hε, htest⟩ := R.control U hU
    refine ⟨R.order N, fun x hx => ?_⟩
    obtain ⟨t, ⟨y, hy, he⟩, ht⟩ :=
      ((R.representatives (P x)).and (R.small (P x) N hx hε)).exists
    refine ⟨y, htest y ?_, hy⟩
    intro d n hn z hz
    have hagree : (fun a => A.tests.eval (R.index d a) (P y)) =ᶠ[𝓝 z]
        (fun a => R.χ d t a * (charts d).extend (P x) a) := by
      filter_upwards [(R.isOpen d).mem_nhds hz] with a ha
      exact he d a ha
    rw [(hagree.iteratedFDeriv ℝ n).eq_of_nhds]
    exact ht d n hn z

variable [∀ d, FiniteDimensional ℝ (charts d).E]
  [IsUniformAddGroup E] [ContinuousSMul ℂ E] [FirstCountableTopology E] [CompleteSpace E]
  {S : Set A.X} (cut : A.Cutoffs S L)
  (hS : ∀ d (v : (charts d).Ω), ((charts d).ray v).Over S)

include R cut in
theorem injective : Function.Injective (regular charts hS) :=
  regular_injective charts hS fun x => (R.stage.full cut hS x).mpr

end Patches
end Langlands.Endoscopy.GeometricTransfer.ArchOrbital.Chamber
