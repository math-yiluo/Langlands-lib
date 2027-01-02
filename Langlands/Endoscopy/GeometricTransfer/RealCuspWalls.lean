import Langlands.Endoscopy.GeometricTransfer.ChamberWalls
import Langlands.Endoscopy.GeometricTransfer.RealCuspExtension

/-! # Smooth extension of signed elliptic functions across a wall arrangement -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.Walls
open Langlands.Analysis RealRoot
open private incident from Langlands.Endoscopy.GeometricTransfer.ChamberWalls
attribute [local instance] finite

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (W : Walls V)

/-- Smooth sector formulas on a common open convex neighbourhood. -/
structure Pieces where
  U : Set V
  isOpen : IsOpen U
  convex : Convex ℝ U
  zero : 0 ∈ U
  value : Set W.I → V → ℂ
  smooth : ∀ c, ContDiffOn ℝ ∞ (value c) U

namespace Pieces
variable {W} (P : W.Pieces)

/-- Only points lying on exactly one wall occur here. -/
def Match : Prop := ∀ x ∈ P.U ∩ W.simple, ∀ c d, x ∈ closure (W.sector c) →
  x ∈ closure (W.sector d) → ∀ n : ℕ,
    iteratedFDeriv ℝ n (P.value c) x = iteratedFDeriv ℝ n (P.value d) x

def read (x : V) : ℂ := P.value (W.sign x) x

theorem local_eq {x : V} (hx : x ∈ W.regular) : P.read =ᶠ[𝓝 x] P.value (W.sign x) := by
  filter_upwards [W.sign_constant hx] with z hz
  rw [read, hz]

theorem smooth_regular : ContDiffOn ℝ ∞ P.read (P.U ∩ W.regular) := fun _ hx =>
  (((P.smooth _).contDiffAt (P.isOpen.mem_nhds hx.1)).congr_of_eventuallyEq
    (P.local_eq hx.2)).contDiffWithinAt

private theorem derivative (n : ℕ) {x : V} (hx : x ∈ W.regular) :
    iteratedFDeriv ℝ n P.read x = iteratedFDeriv ℝ n (P.value (W.sign x)) x :=
  ((P.local_eq hx).iteratedFDeriv ℝ n).eq_of_nhds

private theorem continuous_derivative (n : ℕ) {x : V} (hx : x ∈ P.U) (c : Set W.I) :
    ContinuousAt (iteratedFDeriv ℝ n (P.value c)) x :=
  ((P.smooth c).contDiffAt (P.isOpen.mem_nhds hx)).continuousAt_iteratedFDeriv (by simp)

private theorem bounded (n : ℕ) (x : V) (hx : x ∈ P.U) :
    ∃ r > 0, ∃ C, ∀ z ∈ (P.U ∩ W.regular) ∩ Metric.ball x r,
      ‖iteratedFDeriv ℝ n P.read z‖ ≤ C := by
  obtain ⟨b, hb⟩ := (finite_range fun c => ‖iteratedFDeriv ℝ n (P.value c) x‖).bddAbove
  have h : ∀ᶠ z in 𝓝 x, ∀ c, ‖iteratedFDeriv ℝ n (P.value c) z‖ < b + 1 := by
    apply eventually_all.mpr
    intro c
    have hc : ‖iteratedFDeriv ℝ n (P.value c) x‖ ≤ b := hb ⟨c, rfl⟩
    exact (P.continuous_derivative n hx c).norm.tendsto.eventually
      (gt_mem_nhds (hc.trans_lt (lt_add_one b)))
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r, hr, b + 1, fun z hz => ?_⟩
  rw [P.derivative n hz.1.2]
  exact (hs hz.2 _).le

variable [FiniteDimensional ℝ V]

private theorem simple_limit (h : P.Match) (n : ℕ) (x : V) (hx : x ∈ P.U ∩ W.simple) :
    ∃ L, Tendsto (iteratedFDeriv ℝ n P.read) (𝓝[P.U ∩ W.regular] x) (𝓝 L) := by
  obtain ⟨c, hc⟩ := incident W x
  refine ⟨iteratedFDeriv ℝ n (P.value c) x, ?_⟩
  apply tendsto_def.mpr
  intro s hs
  have he : ∀ᶠ z in 𝓝 x, ∀ d, z ∈ W.sector d → iteratedFDeriv ℝ n (P.value d) z ∈ s := by
    apply eventually_all.mpr
    intro d
    by_cases hd : x ∈ closure (W.sector d)
    · rw [h x hx c d hc hd n] at hs
      filter_upwards [(P.continuous_derivative n hx.1 d).tendsto hs] with z hz _
      exact hz
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hd] with z hz hs'
      exact (hz (subset_closure hs')).elim
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds he] with z hz hd
  rw [mem_preimage, P.derivative n hz.2]
  exact hd _ ⟨hz.2, rfl⟩

private theorem generic_local : P.U ×ˢ P.U ⊆ closure {p : V × V |
    IsGenericSegment (P.U ∩ W.regular) (P.U ∩ W.simple) p.1 p.2} := by
  let J := {p : W.I × W.I // p.1 ≠ p.2}
  refine subset_closure_genericSegments_of_hyperplanes P.isOpen P.convex
    W.form W.ne (fun j : J => W.form j.val.1) (fun j : J => W.form j.val.2)
    (fun j => W.independent _ _ j.property) (fun _ hU h => ⟨hU, h⟩) ?_ ?_
  · intro x hU hx
    exact Classical.byContradiction fun h => hx ⟨hU, fun i hi => h ⟨i, hi⟩⟩
  · intro x hU hx hs
    exact ⟨hU, fun h => hx ⟨hU, h⟩, fun i j hij => hs ⟨(i,j), hij⟩⟩

/-- The same extension works for all derivative orders and at every intersection. -/
theorem extend (h : P.Match) : ContDiffOn ℝ ∞ (extendFrom (P.U ∩ W.regular) P.read) P.U :=
  contDiffOn_extendFrom_of_genericSegments P.isOpen (P.isOpen.inter W.isOpen_regular)
    (subset_closure_forall_ne_zero P.isOpen W.form W.ne) P.generic_local P.smooth_regular
    P.bounded (P.simple_limit h)

theorem smoothAlong (h : P.Match) {R : Set V} {f : V → ℂ}
    (he : ∀ᶠ z in 𝓝 (0 : V), z ∈ R → z ∈ W.regular ∧ P.read z = f z) : SmoothAlong R f := by
  refine ⟨extendFrom (P.U ∩ W.regular) P.read, ?_, ?_⟩
  · filter_upwards [P.isOpen.mem_nhds P.zero] with z hz
    exact (P.extend h).contDiffAt (P.isOpen.mem_nhds hz)
  · filter_upwards [P.isOpen.mem_nhds P.zero, he] with z hz ht hr
    exact (extendFrom_extends P.smooth_regular.continuousOn z ⟨hz, (ht hr).1⟩).trans (ht hr).2

end Pieces
end Langlands.Endoscopy.GeometricTransfer.Walls
