import Langlands.Analysis.GenericSegmentSmoothExtension

/-! # Propagation of equal chamber values across simple walls -/

noncomputable section
open Filter Set Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.Analysis

/-- One real linear form per distinct wall through zero, with proportional
forms removed. -/
structure Walls (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  I : Type
  [finite : Finite I]
  form : I → V →L[ℝ] ℝ
  ne : ∀ i, form i ≠ 0
  independent : ∀ i j, i ≠ j → ∀ a b : ℝ, a • form i + b • form j = 0 → a = 0 ∧ b = 0

namespace Walls
attribute [local instance] finite
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (W : Walls V)

def regular : Set V := {x | ∀ i, W.form i x ≠ 0}

def simple : Set V := {x | x ∉ W.regular ∧ ∀ i j, i ≠ j → W.form i x ≠ 0 ∨ W.form j x ≠ 0}

def sign (x : V) : Set W.I := {i | 0 < W.form i x}

def sector (c : Set W.I) : Set V := {x | x ∈ W.regular ∧ W.sign x = c}

/-- The two sector closures meet at a point of exactly one wall. -/
def Meet (c d : Set W.I) : Prop :=
  ∃ x ∈ W.simple, x ∈ closure (W.sector c) ∧ x ∈ closure (W.sector d)

theorem isOpen_regular : IsOpen W.regular := by
  simp only [regular, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (W.form i).continuous continuous_const

theorem sign_constant {x : V} (hx : x ∈ W.regular) : ∀ᶠ y in 𝓝 x, W.sign y = W.sign x := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i, (0 < W.form i y ↔ 0 < W.form i x) := by
    apply eventually_all.mpr
    intro i
    rcases lt_or_gt_of_ne (hx i) with hi | hi
    · filter_upwards [((W.form i).continuous.tendsto x).eventually (gt_mem_nhds hi)] with y hy
      exact iff_of_false (not_lt.mpr hy.le) (not_lt.mpr hi.le)
    · filter_upwards [((W.form i).continuous.tendsto x).eventually (lt_mem_nhds hi)] with y hy
      exact iff_of_true hy hi
  exact h.mono fun _ hy => Set.ext hy

variable [FiniteDimensional ℝ V]

theorem generic : (univ : Set V) ×ˢ univ ⊆
    closure {p : V × V | IsGenericSegment W.regular W.simple p.1 p.2} := by
  let J := {p : W.I × W.I // p.1 ≠ p.2}
  refine subset_closure_genericSegments_of_hyperplanes isOpen_univ (convex_univ)
    W.form W.ne (fun j : J => W.form j.val.1) (fun j : J => W.form j.val.2)
    (fun j => W.independent _ _ j.property) (fun _ _ h => h) ?_ ?_
  · intro x _ hx
    exact Classical.byContradiction fun h => hx fun i hi => h ⟨i, hi⟩
  · intro x _ hx hs
    exact ⟨hx, fun i j hij => hs ⟨(i,j), hij⟩⟩

private theorem incident (x : V) : ∃ c, x ∈ closure (W.sector c) := by
  have h : x ∈ closure W.regular := by
    apply closure_mono _ (subset_closure_forall_ne_zero isOpen_univ W.form W.ne (mem_univ x))
    exact fun _ hz => hz.2
  have hu : W.regular = ⋃ c, W.sector c := by
    ext y
    exact ⟨fun hy => mem_iUnion.mpr ⟨W.sign y, hy, rfl⟩, fun hy => by
      obtain ⟨c, hc⟩ := mem_iUnion.mp hy
      exact hc.1⟩
  rwa [hu, closure_iUnion_of_finite, mem_iUnion] at h

variable {F : Type*} [NormedAddCommGroup F]
  (f : Set W.I → F) (h : ∀ c d, W.Meet c d → f c = f d)

include h in
theorem limit {x : V} (hx : x ∈ W.simple) : ∃ L, Tendsto (fun y => f (W.sign y))
    (𝓝[W.regular] x) (𝓝 L) := by
  obtain ⟨c, hc⟩ := W.incident x
  have ht : ∀ᶠ y in 𝓝 x, ∀ d, y ∈ W.sector d → x ∈ closure (W.sector d) := by
    apply eventually_all.mpr
    intro d
    by_cases hd : x ∈ closure (W.sector d)
    · exact Eventually.of_forall fun _ _ => hd
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hd] with y hy hyr
    exact (hy (subset_closure hyr)).elim
  refine ⟨f c, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds ht] with y hy he
  exact h c (W.sign y) ⟨x, hx, hc, he _ ⟨hy, rfl⟩⟩

variable [NormedSpace ℝ F]

include h in
/-- Equalities at simple walls suffice, even when the segment joining the two
chosen regular directions passes through multiple walls simultaneously. -/
theorem propagate {x y : V} (hx : x ∈ W.regular) (hy : y ∈ W.regular) :
    f (W.sign x) = f (W.sign y) := by
  have hd (z : V) (hz : z ∈ W.regular) : HasFDerivAt (fun v => f (W.sign v))
      (0 : V →L[ℝ] F) z :=
    (hasFDerivAt_const (f (W.sign z)) z).congr_of_eventuallyEq
      ((W.sign_constant hz).mono fun _ he => congrArg f he)
  have he := norm_sub_le_of_genericSegments W.isOpen_regular W.generic isOpen_univ convex_univ
    (Subset.rfl : (univ : Set V) ⊆ univ) (φ' := fun _ => (0 : V →L[ℝ] F)) hd
    continuousOn_const (fun _ hs => W.limit f h hs) (fun _ _ => ⟨_, tendsto_const_nhds⟩)
    (C := 0) (fun _ _ => le_of_eq (norm_zero)) ⟨hy, mem_univ _⟩ ⟨hx, mem_univ _⟩
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at he
  exact he

end Walls
end Langlands.Endoscopy.GeometricTransfer
