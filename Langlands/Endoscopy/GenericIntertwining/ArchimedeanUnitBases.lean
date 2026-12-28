import Langlands.Endoscopy.GenericIntertwining.ArchimedeanUnitDilation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanVectorApplication

/-! # A simultaneous Cartan paired basis of unit volume at every base crossing -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive ArchimedeanFactors _root_.MeasureTheory WeylLift
  WeylLift.CompactLabel Module
open scoped NNReal

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S T : ParabolicPair R}

private local instance (w : WeylLift P T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P T) : BorelSpace w.domain := ⟨rfl⟩

namespace RootSpectrum

variable (D : RootSpectrum S) (B : RootBases S) (r : ℝ≥0)

/-- Where a split chart exists, the unique scale certified by the vector test. -/
def volumeScale (α : Dual ℝ S.splitPart) : ℝ≥0 :=
  Classical.epsilon fun d => B.VectorVolume r (S.raySpace (-α)) (S.rayExp (-α))
    (S.rayExp α) d (D.blocks α)

open Classical in
/-- Unit dilation from the base-positive direction on each unoriented line. -/
def lineDilation (α : Dual ℝ S.splitPart) : ℝˣ :=
  let g (β : Dual ℝ S.splitPart) := if β ∈ (labeling S).pos (baseLabel S) then
    (D.blocks β).unitDilation (D.volumeScale B r β) else 1
  g α * g (-α)

theorem lineDilation_neg (α : Dual ℝ S.splitPart) :
    D.lineDilation B r (-α) = D.lineDilation B r α := by
  unfold lineDilation
  rw [neg_neg, mul_comm]

theorem lineDilation_pos {α : Dual ℝ S.splitPart} (ha : α ∈ (labeling S).pos (baseLabel S)) :
    D.lineDilation B r (-α) = (D.blocks α).unitDilation (D.volumeScale B r α) := by
  have hn : -α ∉ (labeling S).pos (baseLabel S) := by
    have h := (labeling S).chamber (baseLabel S)
    exact fun ht => (h.neg_mem (h.subset ha)).mp ht ha
  simp [lineDilation, ha, hn]

/-- Pair by Cartan first, then dilate both orientations of every line together. -/
def unitBases : RootBases S := B.paired.dilate (D.lineDilation B.paired r)

theorem cartanPaired_unitBases : (D.unitBases B r).CartanPaired :=
  B.paired.cartanPaired_dilate _ B.cartanPaired_paired (D.lineDilation_neg B.paired r)

end RootSpectrum

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}

theorem SplitWall.changeMeasure {w : WeylLift P T}
    {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ω : Dual ℂ σ.Space}
    {a j : JacquetCell U} {η : Measure w.domain} {L : WallSpectrum} {H : P.splitPart} {q : ℝ≥0}
    (s : SplitWall R χ w σ ω a j η L H q) (μ : Measure w.domain) :
    ∃ d, SplitWall R χ w σ ω a j μ L H d := by
  cases s with
  | real p hw hu hi hℓ d hd b a c hc ha tests cells η =>
    exact ⟨_, .real p hw hu hi hℓ d hd b a c hc ha tests cells μ⟩
  | complex p hw hu hi hℓ d hd b a c hc ha tests cells η =>
    exact ⟨_, .complex p hw hu hi hℓ d hd b a c hc ha tests cells μ⟩

namespace RootSpectrum

/-- Split presentations of individual walls with no prescribed ambient quotient
measure and no consistency assumption on their relative scales. -/
def SplitCharts (D : RootSpectrum S) (σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup)
    (cells : CompactLabel S → JacquetCell U) (χ : U →* ℂˣ) (ω : Dual ℂ σ.Space) : Prop :=
  ∀ (X Y : S.splitPart) α, α ∈ (labeling S).pos (chamber X) →
    RootArrangement.Wall ((labeling S).pos (chamber X)) α →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
    ∃ l n : CompactLabel S, (labeling S).pos (chamber X) = (labeling S).pos l ∧
      (labeling S).pos (chamber Y) = (labeling S).pos n ∧ ∃ η d,
      SplitWall R χ (l.lift.ratio n.lift) (l.lift.act σ) ω (cells l) (cells n)
        η (D.blocks α) (D.axisAt l α) d

variable {D : RootSpectrum S} {q : Dual ℝ S.splitPart → ℝ≥0} {B : RootBases S} {r : ℝ≥0}
  {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {cells : CompactLabel S → JacquetCell U}
  {ω : Dual ℂ σ.Space} {α : Dual ℝ S.splitPart}

theorem SplitWalls.charts (s : D.SplitWalls q B r σ cells χ ω) : D.SplitCharts σ cells χ ω := by
  intro X Y α ha hw he
  obtain ⟨l,n,hl,hn,wall⟩ := s X Y α ha hw he
  exact ⟨l,n,hl,hn,_,_,wall⟩

theorem RealizedAt.volumeScale_eq (s : D.RealizedAt q B r σ cells χ ω α) (hr : r ≠ 0) :
    D.volumeScale B r α = q α := by
  symm
  apply (s.vectorVolume_iff hr).mp
  have h : ∃ d, B.VectorVolume r (S.raySpace (-α)) (S.rayExp (-α))
      (S.rayExp α) d (D.blocks α) := ⟨q α, (s.vectorVolume_iff hr).mpr rfl⟩
  exact Classical.epsilon_spec h

namespace SplitCharts

variable (s : D.SplitCharts σ cells χ ω) (B : RootBases S) (hr : r ≠ 0)

include s hr

theorem walls : D.SplitWalls (D.volumeScale B r) B r σ cells χ ω := by
  intro X Y α ha hw he
  obtain ⟨l,n,hl,hn,η,d,wall⟩ := s X Y α ha hw he
  obtain ⟨k,hk⟩ := wall.changeMeasure (B.quotient r l.lift n.lift)
  refine ⟨l,n,hl,hn,?_⟩
  rw [hl] at ha
  rw [hl,hn] at he
  have hs : D.RealizedAt (fun _ => k) B r σ cells χ ω α := ⟨l,n,ha,he,hk⟩
  rw [hs.volumeScale_eq hr]
  exact hk

theorem unitVectors (j : CompactLabel S) : D.UnitVectors (D.unitBases B r) r j := by
  intro α ha
  have hp := (((labeling S).mem_crossings _ _).mp ha).1
  have hs := (s.walls B.paired hr).exists_wall (((labeling S).chamber _).subset hp)
  exact hs.dilate_unit hr (D.lineDilation_pos B.paired r hp)

theorem scale_one (j : CompactLabel S) (α : Dual ℝ S.splitPart)
    (ha : α ∈ (labeling S).crossings (baseLabel S) j) :
    D.volumeScale (D.unitBases B r) r α = 1 :=
  ((s.walls (D.unitBases B r) hr).unitVectors_iff hr).mp (s.unitVectors B hr j) α ha

end SplitCharts
end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
