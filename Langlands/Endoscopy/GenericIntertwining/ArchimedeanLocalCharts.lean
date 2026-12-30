import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPhaseConjugate
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPhaseAxis
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPhaseImages

/-! # From independent adjacent charts to compatible phase walls -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive WeylLift WeylLift.CompactLabel PhaseCoordinate Module

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S T : ParabolicPair R} {α : Dual ℝ S.splitPart} {a : ℝˣ}

/-- Intrinsic conditions on an oriented phase and axis over the ground character. -/
structure RayPhase (S : ParabolicPair R) (a : ℝˣ) (α : Dual ℝ S.splitPart)
    (g : PhaseCoordinate S.zeroLeviSubgroup) (H : S.splitPart) : Prop where
  axis : RayAxis S α H
  images : Images (S.rayExp α) (S.rayExp (-α)) g
  ground : g.Over a
  measure : g.SelfDual

theorem RayPhase.neg {g : PhaseCoordinate S.zeroLeviSubgroup} {H : S.splitPart}
    (h : RayPhase S a α g H) (ha : α ∈ S.rootDirections.roots) :
    RayPhase S a (-α) g.opposite (-H) := by
  refine ⟨h.axis.neg ha, ?_, (over_opposite _ _).mpr h.ground, ?_⟩
  · rw [neg_neg]
    exact h.images.turn
  · have hs := h.measure
    cases g <;> exact hs

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {l : WeylLift S P} {n : WeylLift S T} {i j : JacquetCell U}
  {f : PhaseCoordinate P.zeroLeviSubgroup} {K : P.splitPart}

theorem PhaseChart.rayPhase (s : PhaseChart R χ (l.ratio n) i j f K) (hf : f.Over a)
    (hl : α ∈ l.positiveDirections) (hn : n.positiveDirections = RootArrangement.cross l.positiveDirections α) :
    RayPhase S a α (f.map l.levi) (l.split K) := by
  refine ⟨?_, s.images.crossing hl hn, (over_map _ _ _).mpr hf, (selfDual_map _ _).mpr s.selfDual⟩
  apply PhaseChart.rayAxis (l := l) (n := n) (χ := χ) (i := i) (j := j) (g := f) _ hl hn
  rwa [LinearEquiv.symm_apply_apply]

/-- The same crossing realizes any allowed choice of the oriented coordinate. -/
theorem PhaseChart.align (s : PhaseChart R χ (l.ratio n) i j f K) (hf : f.Over a)
    (hl : α ∈ l.positiveDirections) (hn : n.positiveDirections = RootArrangement.cross l.positiveDirections α)
    {g : PhaseCoordinate S.zeroLeviSubgroup} {H : S.splitPart} (h : RayPhase S a α g H) :
    PhaseChart R χ (l.ratio n) i j (g.map l.levi.symm) (l.split.symm H) := by
  have d := s.rayPhase hf hl hn
  have e : (f.map l.levi).map l.levi.symm = f := map_cancel l.levi.symm_apply_apply f
  rw [h.axis.unique d.axis, LinearEquiv.symm_apply_apply]
  rcases h.images.compare d.images h.ground d.ground h.measure d.measure with he | he
  · rw [he,e]
    exact s
  · rw [he,map_opposite,e]
    exact s.opposite hf

/-- Each adjacent pair admits some split chart over the same real ground character.
The lift labels, axis and norm-one map are chosen separately at each crossing. -/
structure LocalCharts (S : ParabolicPair R) (cells : CompactLabel S → JacquetCell U)
    (χ : U →* ℂˣ) (a : ℝˣ) : Prop where
  generic : ∀ i, ∃ F, GenericCell F i.pair (cells i) χ
  translations : ∀ i j, (labeling S).pos i = (labeling S).pos j → TranslatedCells i j (cells i) (cells j)
  steps : ∀ (X Y : S.splitPart) α, α ∈ (labeling S).pos (chamber X) →
    RootArrangement.Wall ((labeling S).pos (chamber X)) α →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
    ∃ l n : CompactLabel S, (labeling S).pos (chamber X) = (labeling S).pos l ∧
      (labeling S).pos (chamber Y) = (labeling S).pos n ∧
      ∃ g H, PhaseCoordinate.Over a g ∧ PhaseChart R χ (l.lift.ratio n.lift) (cells l) (cells n) g H

namespace LocalCharts

variable {cells : CompactLabel S → JacquetCell U} (C : LocalCharts S cells χ a)

include C in
theorem exists_phase (ha : α ∈ S.rootDirections.roots) : ∃ g H, RayPhase S a α g H := by
  obtain ⟨X,Y,hx,hw,hy⟩ := exists_adjacent ha
  obtain ⟨l,n,hl,hn,g,H,hg,s⟩ := C.steps X Y α hx hw hy
  rw [hl] at hx
  rw [hl,hn] at hy
  exact ⟨_,_,s.rayPhase hg hx hy⟩

include C in
theorem exists_walls : ∃ W : PhaseWalls S cells χ, ∀ j, W.Over a j := by
  classical
  have e : ∀ α : Dual ℝ S.splitPart, ∃ g H, α ∈ S.rootDirections.roots → RayPhase S a α g H := by
    intro α
    by_cases ha : α ∈ S.rootDirections.roots
    · obtain ⟨g,H,h⟩ := C.exists_phase ha
      exact ⟨g,H,fun _ => h⟩
    · exact ⟨.real (fun _ _ => 1) a 1 zero_lt_one, 0, fun h => (ha h).elim⟩
  choose g H h using e
  let B := (labeling S).pos (baseLabel S)
  let coord := fun α => if α ∈ B then g α else (g (-α)).opposite
  let axis := fun α => if α ∈ B then H α else -H (-α)
  have hb (α) (ha : α ∈ S.rootDirections.roots) : -α ∈ B ↔ α ∉ B :=
    ((labeling S).chamber (baseLabel S)).neg_mem ha
  have hp (α) (ha : α ∈ S.rootDirections.roots) : RayPhase S a α (coord α) (axis α) := by
    by_cases hx : α ∈ B
    · simpa only [axis,coord,ite_eq_left hx] using h α ha
    · have hn := S.rootDirections.neg ha
      simpa only [axis,coord,ite_eq_right hx,neg_neg] using (h (-α) hn).neg hn
  have hax (α) (ha : α ∈ S.rootDirections.roots) : axis (-α) = -axis α :=
    (hp _ (S.rootDirections.neg ha)).axis.unique ((hp _ ha).neg ha).axis
  have hco (α) (ha : α ∈ S.rootDirections.roots) : coord (-α) = (coord α).opposite := by
    by_cases hx : α ∈ B <;> simp [coord,hb α ha,hx,opposite_opposite]
  refine ⟨⟨axis,coord,hax,hco,C.generic,C.translations,?_⟩,?_⟩
  · intro X Y α hx hw hy
    obtain ⟨l,n,hl,hn,f,K,hf,s⟩ := C.steps X Y α hx hw hy
    have ha := ((labeling S).chamber (chamber X)).subset hx
    rw [hl] at hx
    rw [hl,hn] at hy
    exact ⟨l,n,hl,hn,s.align hf hx hy (hp _ ha)⟩
  · intro j α hα
    exact (hp α (((labeling S).chamber (baseLabel S)).subset
      (((labeling S).mem_crossings _ _).mp hα).1)).ground

/-- A simultaneous choice of phase walls. -/
def walls : PhaseWalls S cells χ := C.exists_walls.choose

theorem walls_over (j : CompactLabel S) : C.walls.Over a j := C.exists_walls.choose_spec j

end LocalCharts

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
