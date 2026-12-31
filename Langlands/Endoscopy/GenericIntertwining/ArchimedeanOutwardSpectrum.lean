import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPositionTransport
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLocalComparison

/-! # Recovering the root spectrum from outward crossings -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive ArchimedeanFactors WeylLift WeylLift.CompactLabel PhaseCoordinate Module

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {cells : CompactLabel S → JacquetCell U} {a : ℝˣ} {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}
  {D : RootSpectrum S}

/-- Weighted split charts for the crossings directed away from the base chamber. -/
def RootSpectrum.OutwardSteps (D : RootSpectrum S) (σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup)
    (cells : CompactLabel S → JacquetCell U) (χ : U →* ℂˣ) (ω : Dual ℂ σ.Space) : Prop :=
  ∀ (X Y : S.splitPart) α, α ∈ (labeling S).pos (baseLabel S) → α ∈ (labeling S).pos (chamber X) →
    RootArrangement.Wall ((labeling S).pos (chamber X)) α →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
    ∃ l n : CompactLabel S, (labeling S).pos (chamber X) = (labeling S).pos l ∧
      (labeling S).pos (chamber Y) = (labeling S).pos n ∧
      SplitWallChart R χ (l.lift.ratio n.lift) (l.lift.act σ) ω (cells l) (cells n)
        (D.blocks α) (D.axisAt l α)

namespace OutwardCharts

variable (C : OutwardCharts S cells χ a)

include C

theorem exists_phase (hn : Nontrivial σ.Space)
    (hs : ∀ m, ∃ z : ℂ, σ.action m = z • ContinuousLinearMap.id ℂ _)
    {α : Dual ℝ S.splitPart} (hb : α ∈ (labeling S).pos (baseLabel S)) :
    ∃ g H L, RayPhase S a α g H ∧ Weight σ g L := by
  obtain ⟨X,Y,hx,hw,hy⟩ := exists_adjacent (((labeling S).chamber _).subset hb)
  obtain ⟨l,n,hl,hj,f,K,hf,s⟩ := C.steps X Y α hb hx hw hy
  rw [hl] at hx
  rw [hl,hj] at hy
  have p := s.rayPhase hf hx hy
  obtain ⟨L,hL⟩ := (s.align hf hx hy p).exists_weight (σ := l.lift.act σ) hn
    (fun m => hs (l.lift.levi m))
  exact ⟨_,_,L,p,(l.lift.phaseWeight_iff σ _ L).mp hL⟩

theorem exists_spectrum (hn : Nontrivial σ.Space)
    (hs : ∀ m, ∃ z : ℂ, σ.action m = z • ContinuousLinearMap.id ℂ _) :
    ∃ D : RootSpectrum S, D.Detected σ a := by
  classical
  let B := (labeling S).pos (baseLabel S)
  have e : ∀ α : Dual ℝ S.splitPart, ∃ g H L, α ∈ B → RayPhase S a α g H ∧ Weight σ g L := by
    intro α
    by_cases hb : α ∈ B
    · obtain ⟨g,H,L,h⟩ := C.exists_phase hn hs hb
      exact ⟨g,H,L,fun _ => h⟩
    · exact ⟨.real (fun _ _ => 1) a 1 zero_lt_one, 0, ⟨[]⟩, fun h => (hb h).elim⟩
  choose g H L h using e
  let coord := fun α => if α ∈ B then g α else (g (-α)).opposite
  let axis := fun α => if α ∈ B then H α else -H (-α)
  let blocks := fun α => if α ∈ B then L α else (L (-α)).dual
  have hb (α) (ha : α ∈ S.rootDirections.roots) : -α ∈ B ↔ α ∉ B :=
    ((labeling S).chamber (baseLabel S)).neg_mem ha
  have hp (α) (ha : α ∈ S.rootDirections.roots) :
      RayPhase S a α (coord α) (axis α) ∧ Weight σ (coord α) (blocks α) := by
    by_cases hx : α ∈ B
    · simpa only [axis,coord,blocks,ite_eq_left hx] using h α hx
    · obtain ⟨p,w⟩ := h (-α) ((hb α ha).mpr hx)
      simp only [axis,coord,blocks,ite_eq_right hx]
      exact ⟨by simpa only [neg_neg] using p.neg (S.rootDirections.neg ha),w.opposite⟩
  have ne (α) (ha : α ∈ S.rootDirections.roots) : axis α ≠ 0 := by
    intro he
    have hv := (hp α ha).1.axis.value
    rw [he,map_zero] at hv
    exact two_ne_zero hv.symm
  have hax (α) (ha : α ∈ S.rootDirections.roots) : axis (-α) = -axis α :=
    (hp _ (S.rootDirections.neg ha)).1.axis.unique ((hp _ ha).1.neg ha).axis
  have hd (α) (ha : α ∈ S.rootDirections.roots) : blocks (-α) = (blocks α).dual := by
    by_cases hx : α ∈ B <;> simp [blocks,hb α ha,hx,WallSpectrum.dual_dual]
  exact ⟨⟨axis,blocks,ne,hax,hd⟩,fun α ha => ⟨coord α,hp α ha⟩⟩

theorem weighted (h : D.Detected σ a) (ℓ : σ.Space →L[ℂ] ℂ) :
    D.OutwardSteps σ cells χ ℓ.toLinearMap := by
  intro X Y α hb hx hw hy
  obtain ⟨l,n,hl,hj,f,K,hf,s⟩ := C.steps X Y α hb hx hw hy
  obtain ⟨g,p,w⟩ := h α (((labeling S).chamber _).subset hb)
  rw [hl] at hx
  rw [hl,hj] at hy
  exact ⟨l,n,hl,hj,(s.align hf hx hy p).weighted ((l.lift.phaseWeight_iff σ _ _).mpr w) ℓ⟩

end OutwardCharts
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
