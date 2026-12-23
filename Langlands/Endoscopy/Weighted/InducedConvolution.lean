import Langlands.Endoscopy.Weighted.InducedBlocks

/-! # Splitting measured products on every induced face -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection Classical

universe x y a b c v w
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

variable {D : BasedDatum.{a,b,c}} {Γ : Type v} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D}
  {R : Node S}

namespace InvariantCut
variable (h : InvariantCut σ M) {E : RootInduction ρ σ S M}

/-- Multiply two tables of ordinary values, using the unique admitting Levi
of a subsystem and zero outside the admitted rows. -/
def convolution (E : RootInduction ρ σ S M) (e : V ≃ₗ[ℝ] RealCocharacters D)
    (f g : Node S → ℂ) (R : Node S) : ℂ :=
  if hr : ∃ L, (h.cuts E).Admits L R then
    ∑ A, ∑ B, ((h.spaces e).d hr.choose A B : ℂ) *
      ((h.cuts E).face A).value f R * ((h.cuts E).face B).value g R
  else 0

theorem convolution_at (he : InvariantFrame σ e) {L : h.Interval}
    (hr : (h.cuts E).Admits L R) (f g : Node S → ℂ) :
    h.convolution E e f g R = ∑ A, ∑ B, ((h.spaces e).d L A B : ℂ) *
      ((h.cuts E).face A).value f R * ((h.cuts E).face B).value g R := by
  have hex : ∃ L, (h.cuts E).Admits L R := ⟨L, hr⟩
  rw [convolution, dite_eq_left hex, h.admits_unique he hex.choose_spec hr]

theorem convolution_ordinary (he : InvariantFrame σ e)
    (H : (h.cuts E).Centers (h.spaces e)) {Place : Type*} (P : PlacePartition Place)
    (f g : Node S → ℂ) :
    H.rows.Ordinary P (P.assemble f g (h.convolution E e f g)) := by
  intro L R hr
  rw [PlacePartition.assemble_whole, PlacePartition.assemble_keep, PlacePartition.assemble_remove]
  exact h.convolution_at he (L := L) (R := R) (E := E) hr f g

private theorem value_cut {A B : h.Interval} (hab : A ≤ B) (f : Node S → ℂ) :
    ((h.cuts E).face A).value f (((h.cuts E).face B).cut R) =
      ((h.cuts E).face A).value f R := by
  have hcut : ((h.cuts E).face A).cut (((h.cuts E).face B).cut R) =
      ((h.cuts E).face A).cut R := by
    apply Subtype.ext
    change (R.val ∩ B.roots) ∩ A.roots = R.val ∩ A.roots
    rw [Set.inter_assoc, Set.inter_eq_self_of_subset_right (show A.roots ⊆ B.roots from hab)]
  have hp : ((h.cuts E).face A).Present (((h.cuts E).face B).cut R) ↔
      ((h.cuts E).face A).Present R := by
    unfold LeviFace.Present LeviFace.Zcut
    rw [hcut]
  by_cases ha : ((h.cuts E).face A).Present R
  · rw [LeviFace.value, LeviFace.value, ite_eq_left (hp.mpr ha), ite_eq_left ha, hcut]
  · rw [LeviFace.value, LeviFace.value, ite_eq_right (mt hp.mp ha), ite_eq_right ha]

end InvariantCut

namespace InducedDatum
variable (F : InducedDatum ρ R) (h : InvariantCut σ M) {k : InvariantCut F.η F.T}
  (E : RootInduction ρ σ S M) (he : InvariantFrame σ e)

include he E in
theorem d_liftCut_at (L A B : k.Interval) :
    (h.spaces e).d (F.liftCut h L) (F.liftCut h A) (F.liftCut h B) =
      (k.spaces (F.frame e)).d L A B := by
  have hb : (h.spaces e).flat ⊥ = (k.spaces (F.frame e)).flat ⊥ := by
    rw [InvariantCut.flat, InvariantCut.flat, InvariantCut.Interval.roots_bot,
      InvariantCut.Interval.roots_bot, F.flat_push, F.push_base]
    exact (he.center_index_iff (he.twist E) E.center_le).mp E.elliptic
  simp only [LeviSpaces.d, F.liftCut_le_iff h E he, LeviSpaces.relative,
    F.flat_liftCut h E he, hb]

include he in
private theorem sum_lifted (k : InvariantCut F.η F.T) (f : k.Interval → ℂ) (g : h.Interval → ℂ)
    (hz : ∀ A, ¬ ((h.cuts E).face A).Present R → g A = 0)
    (hf : ∀ A, f A = g (F.liftCut h A)) : ∑ A, f A = ∑ B, g B := by
  let φ := F.cutEquiv h k E he
  refine Fintype.sum_of_injective (fun A => (φ A).val)
    (Subtype.val_injective.comp φ.injective) f g ?_ hf
  intro B hB
  exact hz B fun hp => hB ⟨φ.symm ⟨B, hp⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨B, hp⟩)⟩

include he in
theorem convolution_nodeAt {N : h.Interval} (hr : (h.cuts E).Admits N R)
    (f g : Node S → ℂ) (L : k.Interval) :
    h.convolution E e f g (F.nodeAt L) = ∑ A, ∑ B,
      ((k.fixedSpaces (F.frame e)).d L A B : ℂ) * f (F.nodeAt A) * g (F.nodeAt B) := by
  rw [h.convolution_at he (F.nodeAt_admits h E he hr L)]
  trans ∑ A, ∑ B, ((h.spaces e).d (F.liftCut h L) A B : ℂ) *
      ((h.cuts E).face A).value f R * ((h.cuts E).face B).value g R
  · refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    by_cases hd : (h.spaces e).d (F.liftCut h L) A B = 0
    · simp [hd]
    obtain ⟨ha, hb, -⟩ := ((h.spaces e).d_ne_zero_iff _ _ _).mp hd
    rw [← F.cut_liftCut h E he L, h.value_cut ha f, h.value_cut hb g]
  symm
  refine F.sum_lifted h E he k _ _ ?_ fun A => F.sum_lifted h E he k _ _ ?_ ?_
  · intro A ha
    simp [LeviFace.value, ha]
  · intro B hb
    simp [LeviFace.value, hb]
  · intro B
    simp only [F.d_liftCut_at h E he, k.d_fixedSpaces, LeviFace.value,
      ite_eq_left (F.present_liftCut h E he _), F.cut_liftCut h E he]

include he in
/-- Realizing two tables by blocks on a row realizes their convolution on
the same row, including all of its proper Levis. -/
theorem product_nodeAt {N : h.Interval} (hr : (h.cuts E).Admits N R)
    {hd : LeviDirections F.η F.T} {hi : InvariantFrame F.η (F.frame e)}
    (B C : LeviBlock.{w,x,y} (k.fixedRow hd hi ⊤)) {f g : Node S → ℂ}
    (hb : ∀ A, B.value A = f (F.nodeAt A)) (hc : ∀ A, C.value A = g (F.nodeAt A))
    (L : k.Interval) :
    (B.product C (k.hasRows hd hi)).value L = h.convolution E e f g (F.nodeAt L) := by
  rw [LeviBlock.product_value, F.convolution_nodeAt h E he hr]
  simp only [hb, hc]

end InducedDatum
end Langlands.Endoscopy.Weighted
