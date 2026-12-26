import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootIntegrals
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallSpectrum

/-! # The graded Arthur product over crossed directions -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Analysis.Meromorphic Set
open scoped NNReal Manifold

namespace Langlands.RealReductive.RootArrangement.Labeling

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {Φ : RootArrangement W}
  {ι : Type*} (C : Φ.Labeling ι) (i j k : ι)

/-- Directions positive at the source and negative at the target. -/
def crossings : Finset W := (show (C.pos i \ C.pos j).Finite from (C.chamber i).finite.sdiff).toFinset

theorem mem_crossings {α : W} : α ∈ C.crossings i j ↔ α ∈ C.pos i ∧ α ∉ C.pos j :=
  Set.Finite.mem_toFinset _

theorem crossings_empty (h : C.pos i = C.pos j) : C.crossings i j = ∅ := by
  ext α
  simp [mem_crossings, h]

theorem crossings_cross {α : W} (ha : α ∈ C.pos i) (he : C.pos j = cross (C.pos i) α) :
    C.crossings i j = {α} ∧ C.crossings j i = {-α} := by
  have hn := (C.chamber i).neg_mem ((C.chamber i).subset ha)
  have hna : -α ∉ C.pos i := fun h => hn.mp h ha
  have hne : α ≠ -α := fun h => hna (h ▸ ha)
  constructor
  · ext β
    rw [mem_crossings, he, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, h⟩
      exact Classical.byContradiction fun hne' => h (Or.inr ⟨hb, hne'⟩)
    · rintro rfl
      exact ⟨ha, fun h => h.elim hne (fun h' => h'.2 rfl)⟩
  · ext β
    rw [mem_crossings, he, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, h⟩
      exact Or.resolve_right hb (fun h' => h h'.1)
    · rintro rfl
      exact ⟨Or.inl rfl, hna⟩

theorem prod_crossings {M : Type*} [CommMonoid M] (f : W → M) (h : C.Between i j k) :
    (∏ α ∈ C.crossings i k, f α) =
      (∏ α ∈ C.crossings i j, f α) * (∏ α ∈ C.crossings j k, f α) := by
  classical
  have hd : Disjoint (C.crossings i j) (C.crossings j k) := by
    rw [Finset.disjoint_left]
    intro α hij hjk
    exact ((C.mem_crossings i j).mp hij).2 ((C.mem_crossings j k).mp hjk).1
  have he : C.crossings i k = C.crossings i j ∪ C.crossings j k := by
    ext α
    simp only [Finset.mem_union, mem_crossings]
    constructor
    · rintro ⟨hi, hk⟩
      by_cases hj : α ∈ C.pos j
      · exact Or.inr ⟨hj, hk⟩
      · exact Or.inl ⟨hi, hj⟩
    · rintro (⟨hi, hj⟩ | ⟨hj, hk⟩)
      · exact ⟨hi, fun hk => hj (h ⟨hi, hk⟩)⟩
      · have ha := (C.chamber j).subset hj
        refine ⟨?_, hk⟩
        by_contra hi
        exact ((C.chamber j).neg_mem ha).mp
          (h ⟨((C.chamber i).neg_mem ha).mpr hi, ((C.chamber k).neg_mem ha).mpr hk⟩) hj
  rw [he, Finset.prod_union hd]

end Langlands.RealReductive.RootArrangement.Labeling

namespace Langlands.Endoscopy.GenericIntertwining

open ArchimedeanFactors

theorem ArchimedeanFactors.WallSpectrum.dual_dual (D : WallSpectrum) : D.dual.dual = D := by
  have h (b : WallBlock) : b.dual.dual = b := by
    cases b <;> simp [WallBlock.dual, RealBlocks.dual_dual, ComplexBlocks.dual_dual]
  cases D
  simp [WallSpectrum.dual, List.map_map, Function.comp_def, h]

namespace SmoothModel

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R}

open WeylLift WeylLift.CompactLabel

/-- Graded Weil data and the vector at which the inducing parameter is evaluated
for each oriented root ray. Reversing orientation dualizes the data. -/
structure RootSpectrum (S : ParabolicPair R) where
  axis : Module.Dual ℝ S.splitPart → S.splitPart
  blocks : Module.Dual ℝ S.splitPart → WallSpectrum
  nonzero : ∀ α ∈ S.rootDirections.roots, axis α ≠ 0
  axis_neg : ∀ α ∈ S.rootDirections.roots, axis (-α) = -axis α
  blocks_neg : ∀ α ∈ S.rootDirections.roots, blocks (-α) = (blocks α).dual

namespace RootSpectrum

/-- Extend data on the positive rays by the duality convention. -/
def ofPositive (H : Module.Dual ℝ S.splitPart → S.splitPart)
    (D : Module.Dual ℝ S.splitPart → WallSpectrum)
    (hne : ∀ α ∈ S.rootDirections.roots, 0 < α S.regularElement → H α ≠ 0) :
    RootSpectrum S where
  axis α := if 0 < α S.regularElement then H α else -H (-α)
  blocks α := if 0 < α S.regularElement then D α else (D (-α)).dual
  nonzero α ha := by
    rcases ha with ⟨β, hb, rfl⟩
    have h : S.rootRay β ∈ S.rootDirections.roots := ⟨β, hb, rfl⟩
    split
    · exact hne _ h ‹_›
    · apply neg_ne_zero.mpr
      apply hne _ (S.rootDirections.neg h)
      have he := S.rootRay_abs hb
      rw [LinearMap.neg_apply, neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt ‹_›) (fun hz => by simp [hz] at he)
  axis_neg α ha := by
    rcases ha with ⟨β, hb, rfl⟩
    have he := S.rootRay_abs hb
    rcases (show S.rootRay β S.regularElement ≠ 0 from fun hz => by simp [hz] at he).lt_or_gt with h|h
    · simp [h, h.not_gt]
    · simp [h, h.not_gt]
  blocks_neg α ha := by
    rcases ha with ⟨β, hb, rfl⟩
    have he := S.rootRay_abs hb
    rcases (show S.rootRay β S.regularElement ≠ 0 from fun hz => by simp [hz] at he).lt_or_gt with h|h
    · simp [h, h.not_gt, WallSpectrum.dual_dual]
    · simp [h, h.not_gt]

variable (D : RootSpectrum S) (i j k : CompactLabel S)

/-- Evaluation vector in the coordinates at the source of the ratio. -/
def axisAt (α : Module.Dual ℝ S.splitPart) : i.pair.splitPart := i.lift.split.symm (D.axis α)

theorem axisAt_ne {α : Module.Dual ℝ S.splitPart} (ha : α ∈ S.rootDirections.roots) :
    D.axisAt i α ≠ 0 := (map_ne_zero_iff _ i.lift.split.symm.injective).mpr (D.nonzero α ha)

/-- Product of the Arthur multipliers of the inverted grades. -/
def multiplier : RatioMultiplier S where
  scalar i j t := ∏ α ∈ (labeling S).crossings i j, (D.blocks α).forward (t (D.axisAt i α))
  domain i j := {t | ∀ α ∈ (labeling S).crossings i j,
    AnalyticAt ℂ (D.blocks α).forward (t (D.axisAt i α))}
  mero i j := isMeromorphicOn_wall_prod ((labeling S).crossings i j)
    (fun α => (D.blocks α).forward) (fun α => i.pair.wallEval (D.axisAt i α))
    (fun α _ => (D.blocks α).forward_meromorphic)
    (fun _ h => i.pair.wallEval_surjective (D.axisAt_ne i
      (((labeling S).chamber i).subset (((labeling S).mem_crossings i j).mp h).1)))

theorem imaginary_mem {t : i.pair.ComplexDual} (ht : ∀ X, (t X).re = 0) :
    t ∈ D.multiplier.domain i j :=
  fun α _ => (D.blocks α).forward_analytic (ht _)

theorem scalar_one (h : (labeling S).pos i = (labeling S).pos j) (t : i.pair.ComplexDual) :
    D.multiplier.scalar i j t = 1 := by
  simp [multiplier, (labeling S).crossings_empty i j h]

theorem axisAt_transport (α : Module.Dual ℝ S.splitPart) :
    (i.lift.ratio j.lift).split (D.axisAt j α) = D.axisAt i α := by
  change i.lift.split.symm (j.lift.split (j.lift.split.symm _)) = _
  rw [j.lift.split.apply_symm_apply]
  rfl

theorem scalar_mul (h : (labeling S).Between i j k) (t : i.pair.ComplexDual) :
    D.multiplier.scalar i k t =
      D.multiplier.scalar i j t * D.multiplier.scalar j k ((i.lift.ratio j.lift).parameter t) := by
  refine ((labeling S).prod_crossings i j k
    (fun α => (D.blocks α).forward (t (D.axisAt i α))) h).trans ?_
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun α _ => ?_)
  change _ = (D.blocks α).forward (t ((i.lift.ratio j.lift).split (D.axisAt j α)))
  rw [D.axisAt_transport]

theorem scalar_cross {α : Module.Dual ℝ S.splitPart} (ha : α ∈ (labeling S).pos i)
    (he : (labeling S).pos j = RootArrangement.cross ((labeling S).pos i) α) :
    (∀ t, D.multiplier.scalar i j t = (D.blocks α).forward (t (D.axisAt i α))) ∧
    (∀ t, D.multiplier.scalar j i t = (D.blocks α).backward
      (t ((i.lift.ratio j.lift).split.symm (D.axisAt i α)))) := by
  obtain ⟨hf, hb⟩ := (labeling S).crossings_cross i j ha he
  have hr := ((labeling S).chamber i).subset ha
  refine ⟨fun t => by simp [multiplier, hf], fun t => ?_⟩
  have hv : D.axisAt j (-α) = -D.axisAt j α := by rw [axisAt, D.axis_neg α hr, map_neg]; rfl
  rw [← D.axisAt_transport i j α, LinearEquiv.symm_apply_apply]
  simp only [multiplier, hb, Finset.prod_singleton, D.blocks_neg α hr, hv, map_neg,
    WallSpectrum.backward]

/-- With the graded product, the only outstanding integral-system condition
is the inverse relation across single walls with identity representatives. -/
theorem integralSystem (B : RootBases S) {r : ℝ≥0} (hr : r ≠ 0)
    {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup} (hi : σ.IsIrreducible) (hu : σ.IsUnitary)
    (hw : ∀ X Y, (labeling S).Adjacent (chamber X) (chamber Y) →
      (B.integral hr hi hu D.multiplier (chamber X) (chamber Y)).Reversible
        (B.integral hr hi hu D.multiplier (chamber Y) (chamber X))) :
    IntegralSystem (B.integral hr hi hu D.multiplier) :=
  B.integralSystem hr hi hu D.multiplier
    (fun l m h => ⟨univ, isOpen_univ, univ_nonempty, fun t _ => D.scalar_one l m h t⟩)
    (fun l m n h => ⟨univ, isOpen_univ, univ_nonempty, fun t _ => D.scalar_mul l m n h t⟩) hw

end RootSpectrum

end SmoothModel

end Langlands.Endoscopy.GenericIntertwining
