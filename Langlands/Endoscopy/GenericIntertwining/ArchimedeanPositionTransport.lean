import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootPosition

/-! # Generic positions from chamber representatives -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive WeylLift WeylLift.CompactLabel Module _root_.MeasureTheory
open private exp_surj from Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitGeneric
open private ad_dagger_fixed ad_mul_eq_mul_iff from
  Langlands.Representation.RealReductive.LanglandsClassification.ParabolicClosedChamberConjugation

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {w : WeylLift P Q} {U : Subgroup G} {χ : U →* ℂˣ} {g g' : G}

private theorem minimal_transport (h : P.IsMinimal) (hk : w.rep ∈ R.maximalCompact) : Q.IsMinimal := by
  intro X hX hd hc
  have hm : R.ad w.rep⁻¹ X ∈ P.splitPart := by
    refine h _ (R.ad_mem_lieAlgebra_of_mem _ hX) (ad_dagger_fixed (⟨w.rep,hk⟩ : R.maximalCompact)⁻¹
      hX hd) ?_
    intro H hH
    apply (ad_mul_eq_mul_iff (R := R) w.rep _ _).mp
    rw [R.ad_ad_inv, ← show (w.split.symm ⟨H,hH⟩ : 𝔸) = R.ad w.rep H from w.split_symm_eq_ad _]
    exact hc _ (w.split.symm _).property
  have he := (w.split.symm ⟨_,hm⟩).property
  rw [w.split_symm_eq_ad, Subtype.coe_mk, R.ad_ad_inv] at he
  exact he

private theorem move_positive (hw : w.inversions = ∅) {α : Dual ℝ P.splitPart}
    (ha : α ∈ P.oppositePair.positiveRoots) : w.split.dualMap α ∈ Q.oppositePair.positiveRoots := by
  rw [P.positiveRoots_oppositePair] at ha
  obtain ⟨β,hβ,rfl⟩ := ha
  have hr : Q.IsRoot (w.split.dualMap β) := w.inverseLift.isRoot_split hβ.1
  rw [Q.positiveRoots_oppositePair,map_neg]
  refine ⟨_,⟨hr,(Q.isRoot_apply_regularElement_ne_zero hr).lt_or_gt.resolve_left fun hn => ?_⟩,rfl⟩
  have hi : β ∈ w.inversions := ⟨hβ,hn⟩
  rw [hw] at hi
  exact hi

private theorem move_radical (hw : w.inversions = ∅) {n : G}
    (hn : n ∈ P.oppositePair.nilradicalSubgroup) :
    w.rep * n * w.rep⁻¹ ∈ Q.oppositePair.nilradicalSubgroup := by
  have hl : P.oppositePair.nilradical ≤ Q.oppositePair.nilradical.comap (R.ad w.rep) := by
    refine iSup₂_le fun α ha => ?_
    exact (w.ad_rootSpace_le α).trans (Submodule.comap_mono
      (Q.oppositePair.rootSpace_le_nilradical (move_positive hw ha)))
  obtain ⟨X,hX,rfl⟩ := exp_surj P.oppositePair hn
  rw [← R.exp_adjoint_apply]
  apply Q.oppositePair.exp_mem_nilradicalSubgroup
  rw [R.coe_adjoint_apply, ← R.ad_apply]
  exact hl hX

/-- Transport by a compact lift with empty inversions in both directions. -/
theorem GenericPosition.transport (h : GenericPosition P.oppositePair χ g)
    (hk : w.rep ∈ R.maximalCompact) (hw : w.inversions = ∅) (hi : w.inverseLift.inversions = ∅) :
    GenericPosition Q.oppositePair χ (g * w.rep⁻¹) := by
  have hmin : Q.IsMinimal := minimal_transport (w := w) (show P.IsMinimal from h.minimal) hk
  refine ⟨hmin,
    R.maximalCompact.mul_mem h.compact (R.maximalCompact.inv_mem hk),?_,h.continuous,h.unitary,?_⟩
  · intro x
    rw [show g * w.rep⁻¹ * x * (g * w.rep⁻¹)⁻¹ = g * (w.rep⁻¹ * x * w.rep) * g⁻¹ by group,
      h.radical]
    constructor
    · intro hx
      simpa only [mul_inv_cancel_left,mul_inv_cancel_right,← mul_assoc,mul_inv_cancel,one_mul]
        using move_radical hw hx
    · intro hx
      simpa only [inverseLift, inv_inv] using move_radical hi hx
  · intro α ha
    obtain ⟨β,rfl⟩ := w.split.dualMap.surjective α
    have hb : β ∈ P.oppositePair.simpleRestrictedRoots := by
      refine ⟨?_,?_⟩
      · have hp := move_positive hi ha.1
        change w.split.symm.dualMap (w.split.dualMap β) ∈ P.oppositePair.positiveRoots at hp
        rwa [← LinearEquiv.dualMap_symm,LinearEquiv.symm_apply_apply] at hp
      · intro γ hγ δ hδ he
        exact ha.2 _ (move_positive hw hγ) _ (move_positive hw hδ) (by rw [he,map_add])
    obtain ⟨X,hX,n,hn,hχ⟩ := h.generic β hb
    refine ⟨R.adjoint w.rep X,?_,n,?_,hχ⟩
    · rw [R.coe_adjoint_apply,← R.ad_apply]
      exact w.ad_rootSpace_le β hX
    · rw [hn,R.exp_adjoint_apply]
      group

theorem GenericPosition.same {i j : CompactLabel S} (h : GenericPosition i.pair.oppositePair χ g)
    (hs : (labeling S).pos i = (labeling S).pos j) (he : g * i.lift.rep = g' * j.lift.rep) :
    GenericPosition j.pair.oppositePair χ g' := by
  have ht := h.transport (ratio_compact i j) (empty_of_same hs)
    (by rw [ratio_inverse]; exact empty_of_same hs.symm)
  rwa [show g * (i.lift.ratio j.lift).rep⁻¹ = g' by
    simp only [ratio, mul_inv_rev, inv_inv, ← mul_assoc, he, mul_inv_cancel_right]] at ht

theorem RootPosition.transport {a : ℝˣ} (s : RootPosition R χ a w g g')
    (h : GenericPosition P.oppositePair χ g) : GenericPosition Q.oppositePair χ g' := by
  cases s <;> exact h

/-- Convert a chamber representative to a long representative at a compact label. -/
def longAt (r : Set (Dual ℝ S.splitPart) → G) (i : CompactLabel S) : G :=
  r ((labeling S).pos i) * i.lift.rep⁻¹

/-- Induction from the base label only needs steps losing a base-positive direction. -/
theorem WeylLift.CompactLabel.outward_induction (D : CompactLabel S → CompactLabel S → Prop)
    (same : ∀ i j, (labeling S).pos i = (labeling S).pos j → D i j)
    (wall : ∀ X Y α, α ∈ (labeling S).pos (baseLabel S) → α ∈ (labeling S).pos (chamber X) →
      RootArrangement.Wall ((labeling S).pos (chamber X)) α →
      (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
      D (chamber X) (chamber Y))
    (join : ∀ i j k, (labeling S).Between i j k → D i j → D j k → D i k)
    (j : CompactLabel S) : D (baseLabel S) j := by
  classical
  refine CompactLabel.induction (fun l n => (∀ α ∈ (labeling S).crossings l n,
    α ∈ (labeling S).pos (baseLabel S)) → D l n) (fun i k h _ => same i k h) ?_ ?_ _ j
    (fun _ ha => (((labeling S).mem_crossings _ _).mp ha).1)
  · rintro X Y ⟨α,ha,hw,he⟩ h
    rw [RootArrangement.Labeling.crossings_single ha he] at h
    exact wall X Y α (h α (Finset.mem_singleton_self _)) ha hw he
  · intro l n m hb h₁ h₂ ht
    rw [hb.crossings_union] at ht
    exact join _ _ _ hb (h₁ fun α ha => ht α (Finset.mem_union_left _ ha))
      (h₂ fun α ha => ht α (Finset.mem_union_right _ ha))

/-- One starting position, with signed split charts on outward chamber adjacencies. -/
structure ChamberPositions (S : ParabolicPair R) (χ : U →* ℂˣ) (a : ℝˣ)
    (r : Set (Dual ℝ S.splitPart) → G) : Prop where
  base : GenericPosition S.oppositePair χ (r ((labeling S).pos (baseLabel S)))
  steps : ∀ X Y α, α ∈ (labeling S).pos (baseLabel S) → α ∈ (labeling S).pos (chamber X) →
    RootArrangement.Wall ((labeling S).pos (chamber X)) α →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
    ∃ l n : CompactLabel S, (labeling S).pos (chamber X) = (labeling S).pos l ∧
      (labeling S).pos (chamber Y) = (labeling S).pos n ∧
      RootPosition R χ a (l.lift.ratio n.lift) (longAt r l) (longAt r n)

/-- Phase charts directed away from the base chamber. -/
structure OutwardCharts [MeasurableSpace G] [BorelSpace G] (S : ParabolicPair R)
    (cells : CompactLabel S → JacquetCell U) (χ : U →* ℂˣ) (a : ℝˣ) : Prop where
  generic : ∀ i, ∃ F, GenericCell F i.pair (cells i) χ
  translations : ∀ i j, (labeling S).pos i = (labeling S).pos j → TranslatedCells i j (cells i) (cells j)
  steps : ∀ X Y α, α ∈ (labeling S).pos (baseLabel S) → α ∈ (labeling S).pos (chamber X) →
    RootArrangement.Wall ((labeling S).pos (chamber X)) α →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
    ∃ l n : CompactLabel S, (labeling S).pos (chamber X) = (labeling S).pos l ∧
      (labeling S).pos (chamber Y) = (labeling S).pos n ∧
      ∃ f H, PhaseCoordinate.Over a f ∧ PhaseChart R χ (l.lift.ratio n.lift) (cells l) (cells n) f H

namespace ChamberPositions

variable {r : Set (Dual ℝ S.splitPart) → G} {a : ℝˣ} (C : ChamberPositions S χ a r)

private theorem same {i j : CompactLabel S} (hs : (labeling S).pos i = (labeling S).pos j)
    (hi : GenericPosition i.pair.oppositePair χ (longAt r i)) :
    GenericPosition j.pair.oppositePair χ (longAt r j) := by
  apply hi.same hs
  simp only [longAt,hs,inv_mul_cancel_right]

include C in
theorem generic (i : CompactLabel S) : GenericPosition i.pair.oppositePair χ (longAt r i) := by
  have h : GenericPosition (baseLabel S).pair.oppositePair χ (longAt r (baseLabel S)) := by
    unfold longAt
    rw [show (baseLabel S).lift.rep = 1 from rfl, inv_one, mul_one]
    exact C.base
  refine CompactLabel.outward_induction (fun l n => GenericPosition l.pair.oppositePair χ (longAt r l) →
    GenericPosition n.pair.oppositePair χ (longAt r n)) (fun _ _ => same) ?_
      (fun _ _ _ _ f g => g ∘ f) i h
  intro X Y α hb ha hw he hx
  obtain ⟨l,n,hl,hn,s⟩ := C.steps X Y α hb ha hw he
  exact same hn.symm (s.transport (same hl hx))

variable [MeasurableSpace G] (μ : Measure U) (hμ : μ.IsHaarMeasure)

def cells (i : CompactLabel S) : JacquetCell U := (C.generic i).full μ hμ

theorem charts [BorelSpace G] : OutwardCharts S (C.cells μ hμ) χ a where
  generic i := ⟨_, (C.generic i).generic_full μ hμ⟩
  translations i j hs := by
    refine ⟨?_,MeasurableEquiv.refl U,MeasurePreserving.id μ,fun _ => rfl⟩
    change longAt r i = longAt r j * (j.lift.rep * i.lift.rep⁻¹)
    rw [longAt,longAt,hs,← mul_assoc,inv_mul_cancel_right]
  steps X Y α hb ha hw hy := by
    obtain ⟨l,n,hl,hn,s⟩ := C.steps X Y α hb ha hw hy
    exact ⟨l,n,hl,hn,s.phase (C.generic l) (C.generic n) μ hμ⟩

end ChamberPositions
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
