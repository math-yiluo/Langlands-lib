import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPhaseChart
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitTrace

/-! # Determining the split axis from a single crossing -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  ArchimedeanFactors WeylLift WeylLift.CompactLabel Module

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S T : ParabolicPair R} {α : Dual ℝ S.splitPart}

/-- A wall in the given oriented direction occurs between two chambers. -/
theorem WeylLift.exists_adjacent (ha : α ∈ S.rootDirections.roots) :
    ∃ X Y : S.splitPart, α ∈ (labeling S).pos (chamber X) ∧
      RootArrangement.Wall ((labeling S).pos (chamber X)) α ∧
      (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α := by
  classical
  obtain ⟨i,j,hα⟩ := exists_crossing ha
  refine CompactLabel.induction (fun l n => α ∈ (labeling S).crossings l n →
    ∃ X Y : S.splitPart, α ∈ (labeling S).pos (chamber X) ∧
      RootArrangement.Wall ((labeling S).pos (chamber X)) α ∧
      (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α)
      ?_ ?_ ?_ i j hα
  · intro l n h
    simp [(labeling S).crossings_empty l n h]
  · rintro X Y ⟨β,hb,hw,hy⟩ h
    rw [RootArrangement.Labeling.crossings_single hb hy, Finset.mem_singleton] at h
    exact h.symm ▸ ⟨X,Y,hb,hw,hy⟩
  · intro l m n ht h₁ h₂ h
    rw [ht.crossings_union, Finset.mem_union] at h
    exact h.elim h₁ h₂

theorem raySum_neg (ha : α ∈ S.rootDirections.roots) : S.raySum (-α) = -S.raySum α := by
  obtain ⟨X,Y,hx,_,hy⟩ := exists_adjacent ha
  let l := (chamber X).lift
  let n := (chamber Y).lift
  change α ∈ l.positiveDirections at hx
  change n.positiveDirections = RootArrangement.cross l.positiveDirections α at hy
  have hn : -α ∉ l.positiveDirections := fun h => (l.directions_chamber.neg_mem ha).mp h hx
  have hn' : -α ∈ n.positiveDirections := by rw [hy]; exact Set.mem_insert _ _
  have he : l.positiveDirections = RootArrangement.cross n.positiveDirections (-α) := by
    rw [hy]
    ext x
    simp only [RootArrangement.cross, neg_neg, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    grind
  ext Z
  rw [LinearMap.neg_apply, l.raySum_cross n hx hy, n.raySum_cross l hn' he, neg_sub]

/-- The trace-dual line with the normalization imposed by the multiplicity-weighted ray sum. -/
structure RayAxis (S : ParabolicPair R) (α : Dual ℝ S.splitPart) (H : S.splitPart) : Prop where
  trace : ∃ c : ℝ, S.IsTraceDual (c • α) H
  value : S.raySum α H = 2

theorem RayAxis.unique {H H' : S.splitPart} (h : RayAxis S α H) (h' : RayAxis S α H') : H = H' := by
  obtain ⟨c,hc⟩ := h.trace
  obtain ⟨d,hd⟩ := h'.trace
  refine ParabolicPair.raySum_unique hc hd ?_ h.value h'.value
  intro hz
  rw [hz,zero_smul] at hc
  have he := hc.unique (H' := 0) (by intro X; rw [Submodule.coe_zero, traceForm_zero_left,
    LinearMap.zero_apply])
  have hv := h.value
  rw [he,map_zero] at hv
  exact two_ne_zero hv.symm

theorem RayAxis.neg {H : S.splitPart} (h : RayAxis S α H) (ha : α ∈ S.rootDirections.roots) :
    RayAxis S (-α) (-H) := by
  obtain ⟨c,hc⟩ := h.trace
  refine ⟨⟨c,?_⟩,?_⟩
  · rw [smul_neg]
    intro X
    rw [Submodule.coe_neg, ← neg_one_smul ℝ (H : 𝔸), traceForm_smul_left, hc,
      neg_one_mul, LinearMap.neg_apply]
  · rw [raySum_neg ha, LinearMap.neg_apply, map_neg, neg_neg, h.value]

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ} {i j : JacquetCell U}

theorem PhaseChart.trace {w : WeylLift P T} {g : PhaseCoordinate P.zeroLeviSubgroup}
    {H : P.splitPart} (s : PhaseChart R χ w i j g H) :
    ∃ c : ℝ, ∀ X : P.splitPart, traceForm (H : 𝔸) X = c * w.rhoDifference X := by
  simp only [rhoDifference_apply]
  cases s with
  | real p hw a c hc ha h => exact p.trace_ambientAxis h.minimal hw 1
  | complex p hw a c hc ha h => exact p.trace_ambientAxis h.minimal hw 2

set_option maxHeartbeats 800000 in
theorem PhaseChart.rayAxis {l : WeylLift S P} {n : WeylLift S T}
    {g : PhaseCoordinate P.zeroLeviSubgroup} {H : S.splitPart}
    (s : PhaseChart R χ (l.ratio n) i j g (l.split.symm H))
    (hl : α ∈ l.positiveDirections) (hn : n.positiveDirections = RootArrangement.cross l.positiveDirections α) :
    RayAxis S α H := by
  have e (X : S.splitPart) : (l.ratio n).rhoDifference (l.split.symm X) = S.raySum α X := by
    rw [rhoDifference_apply,l.raySum_cross n hl hn]
    change _ - T.rho (n.split.symm (l.split (l.split.symm X))) = _
    rw [LinearEquiv.apply_symm_apply]
  obtain ⟨c,hc⟩ := s.trace
  obtain ⟨d,hd⟩ := raySum_eq_smul α
  refine ⟨⟨c*d,?_⟩, (e H).symm.trans s.rho⟩
  intro X
  have he := hc (l.split.symm X)
  rw [e,hd,l.split_symm_eq_ad,R.traceForm_ad,← l.split_eq_ad,LinearEquiv.apply_symm_apply] at he
  rw [he,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
