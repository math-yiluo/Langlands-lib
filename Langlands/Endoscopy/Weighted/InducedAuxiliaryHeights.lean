import Langlands.Endoscopy.Weighted.TransverseDirections
import Langlands.Endoscopy.Weighted.TransverseHeights
import Langlands.Endoscopy.Weighted.AuxiliaryBase
import Langlands.Endoscopy.Weighted.FixedLeviWeight

/-! # Auxiliary height formulas on the full induced interval -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RootInduction Classical Submodule GMFamily

universe z u x y v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {Γ : Type v} [Group Γ] {V : Type w} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Place : Type z}

section OneSide
variable {D : BasedDatum} {σ : Γ →* D.datum.Aut} {S : Set D.I} {H : IsLevi D σ S}
  {e : V ≃ₗ[ℝ] RealCocharacters D} {h : InvariantCut σ S}

open InvariantFrame in
theorem PairedInterval.projectedCoroot_mem {ι : Type*} [PartialOrder ι] [OrderBot ι]
    {G : LeviSpaces ι V} {L : ι} (he : InvariantFrame σ e) {A : Set D.I}
    (hg : G.flat L = fixedFlat e σ A) {i : D.I} (hi : i ∈ A) :
    projectedCoroot G e i ∈ G.relative L := by
  have hy : vector e (D.datum.coroot i) ∈ (G.flat L)ᗮ := by
    rw [hg, ← he.relation_space, baseChange_span, map_span, Set.image_image, Set.image_image]
    change vector e (D.datum.coroot i) ∈ span ℝ (vector e '' (centerRelations D σ A : Set D.Y))
    refine subset_span ⟨_, ?_, rfl⟩
    exact show D.datum.coroot i ∈ (_ ⊔ span ℤ (D.datum.coroot '' A) : Submodule ℤ D.Y) from
      Submodule.mem_sup_right (subset_span ⟨i, hi, rfl⟩)
  refine ⟨starProjection_apply_mem _ _, ?_⟩
  have hz := orthogonal_le (G.antitone (show ⊥ ≤ L from bot_le))
    ((G.flat ⊥).sub_starProjection_mem_orthogonal (vector e (D.datum.coroot i)))
  simpa [projectedCoroot] using ((G.flat L)ᗮ.sub_mem hy hz)

namespace InducedBlocks
variable {R : Node S} (B : InducedBlocks.{u,x,y} σ R e)

/-- The relative space for the weight at the top of an induced row is the
relative space of its admitting Levi in the original arrangement. -/
theorem relative_eq (he : InvariantFrame σ e) {L : h.Interval}
    (hr : (h.cuts (trivial H)).Admits L R) :
    let k := B.directions.cut
    let T := k.fixedRow B.directions B.invariant ⊤
    (relativeSpace T.R ((k.fixedSpaces (B.datum.frame e)).flat ⊥)).map
      (InvariantCut.ambient (B.datum.frame e) B.datum.η).subtype = (h.spaces e).relative L := by
  let k := B.directions.cut
  let T := k.fixedRow B.directions B.invariant ⊤
  have hb : (h.spaces e).flat ⊥ = (k.spaces (B.datum.frame e)).flat ⊥ := by
    rw [InvariantCut.flat, InvariantCut.flat, InvariantCut.Interval.roots_bot,
      InvariantCut.Interval.roots_bot, B.datum.flat_push, B.datum.push_base]
  have ht := B.datum.flat_liftCut h (trivial H) he (⊤ : k.Interval)
  rw [B.datum.liftCut_top h (trivial H) he hr k] at ht
  rw [LeviSpaces.relative, hb, ht]
  exact (InvariantCut.relativeFlat_eq_map (B.datum.frame e) B.datum.η
    (⊥ : k.Interval).roots (⊤ : k.Interval).roots).symm

theorem remove_zero (he : InvariantFrame σ e) {L : h.Interval}
    (hr : (h.cuts (trivial H)).Admits L R) (hl : L ≠ ⊥)
    (hc : B.remove.block.ConstantHeights
      (B.directions.cut.fixedRow B.directions B.invariant ⊤).R) : B.remove.value ⊤ = 0 := by
  rw [B.remove.value_of_constant hc, ite_eq_right]
  intro heq
  apply hl
  apply (h.spaces e).eq_bot_of_relative_eq_bot
  rw [← B.relative_eq he hr]
  rw [relativeSpace,
    (B.directions.cut.fixedRow B.directions B.invariant ⊤).center, heq, inf_orthogonal_eq_bot, Submodule.map_bot]

end InducedBlocks

namespace InducedBlocks
variable {R : Node S} (B : InducedBlocks.{u,x,y} σ R e)

/-- The chamber heights agree on the support of the removed block. -/
def ConstantRemove : Prop :=
  B.remove.block.ConstantHeights (B.directions.cut.fixedRow B.directions B.invariant ⊤).R

/-- A segment in the fixed space, with prescribed direction in the common
Euclidean space and prescribed integral of its scalar parameter. -/
def SegmentRemove (x : V) (z : ℂ) : Prop :=
  ∃ (v : InvariantCut.ambient (B.datum.frame e) B.datum.η) (t : ∀ c, B.remove.block.X c → ℝ),
    v.val = x ∧ B.remove.block.SegmentHeights
      (B.directions.cut.fixedRow B.directions B.invariant ⊤).R v t ∧ B.remove.block.moment t = z

theorem remove_segment (he : InvariantFrame σ e) {L : h.Interval}
    (hr : (h.cuts (trivial H)).Admits L R) (hl : L ≠ ⊥)
    {x : V} {z : ℂ} (hx : x ∈ (h.spaces e).relative L) (hs : B.SegmentRemove x z) :
    B.remove.value ⊤ = if Module.finrank ℝ ((h.spaces e).relative L) = 1 then z * ‖x‖ else 0 := by
  let k := B.directions.cut
  let T := k.fixedRow B.directions B.invariant ⊤
  let U := relativeSpace T.R ((k.fixedSpaces (B.datum.frame e)).flat ⊥)
  obtain ⟨v, t, rfl, hv, hz⟩ := hs
  have hu : U ≠ ⊥ := by
    intro hu
    apply hl
    apply (h.spaces e).eq_bot_of_relative_eq_bot
    rw [← B.relative_eq he hr]
    change U.map _ = ⊥
    rw [hu, Submodule.map_bot]
  rw [← B.relative_eq he hr] at hx
  obtain ⟨y, hy, hyv⟩ := hx
  have hy' : y = v := Subtype.ext hyv
  subst y
  rw [LeviBlock.value_top, B.remove.block.value_of_segment hu hy hv,
    ← B.relative_eq he hr, Submodule.finrank_map_subtype_eq, hz]
  rfl

end InducedBlocks

namespace InducedBlockFamily
variable (I : InducedBlockFamily.{u,x,y} h (trivial H) e)
  (he : InvariantFrame σ e) (P : PlacePartition Place)

/-- Unit behavior in the indicated Levi. -/
def UnitAt (L : h.Interval) : Prop :=
  ∀ R (hr : (h.cuts (trivial H)).Admits L R), (I.row L R hr).ConstantRemove

/-- In the indicated Levi only nodes retaining `i` may have two distinct
heights. All retained segments have the same scalar moment. -/
def TransverseAt (L : h.Interval) (i : D.I) (z : ℂ) : Prop :=
  ∀ R (hr : (h.cuts (trivial H)).Admits L R),
    (i ∈ R.val → (I.row L R hr).SegmentRemove (PairedInterval.projectedCoroot (h.spaces e) e i) z) ∧
    (i ∉ R.val → (I.row L R hr).ConstantRemove)

include he in
theorem zero_of_unit {L : h.Interval} (hl : L ≠ ⊥) (hu : I.UnitAt L) :
    ∀ R, (h.cuts (trivial H)).Admits L R → I.values P P.remove R = 0 := by
  intro R hr
  rw [I.values_at he P hr, InducedBlocks.value_remove]
  exact (I.row L R hr).remove_zero he hr hl (hu R hr)

include he in
theorem singleRoot_of_transverse {L : h.Interval} (hl : L ≠ ⊥) {i : D.I} {z : ℂ}
    (hi : i ∈ L.roots) (ht : I.TransverseAt L i z) :
    (h.cuts (trivial H)).SingleRoot (I.values P) P.remove L i
      (if Module.finrank ℝ ((h.spaces e).relative L) = 1 then
        z * ‖PairedInterval.projectedCoroot (h.spaces e) e i‖ else 0) := by
  intro R hr
  rw [I.values_at he P hr, InducedBlocks.value_remove]
  by_cases hir : i ∈ R.val
  · rw [ite_eq_left hir]
    exact (I.row L R hr).remove_segment he hr hl
      (PairedInterval.projectedCoroot_mem he rfl hi) ((ht R hr).1 hir)
  · rw [ite_eq_right hir]
    exact (I.row L R hr).remove_zero he hr hl ((ht R hr).2 hir)

include he in
theorem remove_base :
    I.values P P.remove ((h.cuts (trivial H)).face ⊥).roots = I.baseValues.2 := by
  rw [I.values_at he P ((h.cuts (trivial H)).admits_roots ⊥), InducedBlocks.value_remove]
  rfl

end InducedBlockFamily
end OneSide

namespace PairedCut.Blocks
variable [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B} {ρ : CommonAction ψ Γ}
  {M : LeviPair ρ} {e : V ≃ₗ[ℝ] RealCocharacters A}
  {hd : LeviDirections ρ.first M.first} {he : InvariantFrame ρ.first e}
  (T : Blocks.{u,x,y} M hd he)

/-- At each nonbase Levi, either all heights are constant on the support,
or there is a corresponding root outside the base with the segment property. -/
def AuxiliaryHeights : Prop :=
  ∀ L : hd.cut.Interval, L ≠ ⊥ →
    (T.left.UnitAt L ∧ T.right.UnitAt (iso M hd.cut L)) ∨
    ∃ (j : B.I) (z : ℂ), j ∈ (iso M hd.cut L).roots ∧ j ∉ M.second ∧
      T.left.TransverseAt L (index ψ j) z ∧ T.right.TransverseAt (iso M hd.cut L) j z

/-- Reduction of the stable auxiliary identity to the two height patterns
and the unweighted base identity. -/
theorem matches_remove (P : PlacePartition Place) (hb : T.left.baseValues.2 = T.right.baseValues.2)
    (ha : T.AuxiliaryHeights) :
    (interval M hd).Matches (T.left.values P) (T.right.values P) P.remove := by
  have he' := (invariantFrame_realPush_iff ρ e).mp he
  apply (interval M hd).matches_auxiliary _ _ _ (E := V)
  intro L
  by_cases hl : L = ⊥
  · subst L
    refine Or.inl ⟨rfl, ?_⟩
    have hroot : ((interval M hd).cuts₂.face ⊥).roots =
        (((cut₂ M hd.cut).cuts (trivial M.levi₂)).face ⊥).roots := by
      apply Subtype.ext
      exact (second_roots M hd ⊥).trans (congrArg InvariantCut.Interval.roots (OrderIso.map_bot _))
    rw [hroot, T.right.remove_base he' P, ← hb]
    exact T.left.remove_base he P
  have hl' : iso M hd.cut L ≠ ⊥ := by
    rw [← (iso M hd.cut).map_bot]
    exact (iso M hd.cut).injective.ne hl
  rcases ha L hl with ⟨hu, hu'⟩ | ⟨j, z, hj, hn, ht, ht'⟩
  · refine Or.inr (Or.inl ⟨fun R hr => ?_, fun R hr => ?_⟩)
    · exact T.left.zero_of_unit he P hl hu R hr
    · exact T.right.zero_of_unit he' P hl' hu' R hr
  have h₁ := T.left.singleRoot_of_transverse he P hl (i := index ψ j) hj ht
  have h₂ := T.right.singleRoot_of_transverse he' P hl' hj ht'
  have hf : (hd.cut.spaces e).relative L =
      ((cut₂ M hd.cut).spaces (e.trans (realPush ψ))).relative (iso M hd.cut L) := by
    rw [LeviSpaces.relative, LeviSpaces.relative, flat₂ M hd e, flat₂ M hd e, OrderIso.map_bot]
  have hx : PairedInterval.projectedCoroot (hd.cut.spaces e) (e.trans (realPush ψ)) j =
      PairedInterval.projectedCoroot ((cut₂ M hd.cut).spaces (e.trans (realPush ψ)))
        (e.trans (realPush ψ)) j := by
    have hbot := flat₂ M hd e ⊥
    rw [OrderIso.map_bot] at hbot
    exact congrArg (fun F : Submodule ℝ V => F.starProjection
      (InvariantFrame.vector (e.trans (realPush ψ)) (B.datum.coroot j))) hbot
  rw [← hf, ← hx] at h₂
  by_cases hd' : Module.finrank ℝ ((hd.cut.spaces e).relative L) = 1
  · rw [ite_eq_left hd'] at h₁ h₂
    apply (interval M hd).auxiliaryAt_coroot he hd.cut (G := hd.cut.spaces e)
      (fun _ => rfl) hd' (j := j) hj hn (z := z)
    · exact fun R hr => h₁ R hr
    · exact fun R hr => h₂ R hr
  · rw [ite_eq_right hd'] at h₁ h₂
    refine Or.inr (Or.inl ⟨fun R hr => ?_, fun R hr => ?_⟩)
    · simpa using h₁ R hr
    · simpa using h₂ R hr

end PairedCut.Blocks
end Langlands.Endoscopy.Weighted
