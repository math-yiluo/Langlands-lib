import Langlands.Endoscopy.Weighted.InducedCutCoordinates
import Langlands.Endoscopy.Weighted.CenterFlatIndex

/-! # The induced Levi interval and the elliptic ambient cuts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.InducedDatum
open Nonstandard CentralProjection

variable {D : BasedDatum} {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {R : Node S} (F : InducedDatum ρ R)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} (h : InvariantCut σ M) {k : InvariantCut F.η F.T}
  (E : RootInduction ρ σ S M) (he : InvariantFrame σ e)

/-- The smallest original Levi containing the base and the indicated induced roots. -/
def liftCut (A : k.Interval) : h.Interval where
  roots := InvariantCut.closure σ (M ∪ F.pushRoots A.roots)
  contains := Set.subset_union_left.trans (InvariantCut.subset_closure _ _)
  cut := InvariantCut.closure_cut _ _

include he E in
theorem flat_liftCut (A : k.Interval) :
    (h.spaces e).flat (F.liftCut h A) = (k.spaces (F.frame e)).flat A := by
  have hb := (he.center_index_iff (he.twist E) E.center_le).mp E.elliptic
  have hs : S ⊆ F.pushRoots A.roots := F.push_base.symm.subset.trans (Set.image_mono A.contains)
  rw [InvariantCut.flat, InvariantCut.flat, F.flat_push]
  change fixedFlat e σ (InvariantCut.closure σ (M ∪ F.pushRoots A.roots)) = _
  rw [InvariantCut.flat_closure]
  ext v
  constructor
  · intro hv
    have hm : v ∈ fixedFlat e σ M :=
      ⟨fun x hx => hv.1 x (Set.image_mono Set.subset_union_left hx), hv.2⟩
    exact ⟨fun x hx => hv.1 x (Set.image_mono Set.subset_union_right hx), (hb.le hm).2⟩
  · intro hv
    have hm := hb.ge (show v ∈ fixedFlat e ρ S from
      ⟨fun x hx => hv.1 x (Set.image_mono hs hx), hv.2⟩)
    refine ⟨?_, hm.2⟩
    rintro _ ⟨j, hj | hj, rfl⟩
    · exact hm.1 _ ⟨j, hj, rfl⟩
    · exact hv.1 _ ⟨j, hj, rfl⟩

include he in
theorem present_iff (B : h.Interval) :
    ((h.cuts E).face B).Present R ↔
      (h.spaces e).flat B = fixedFlat (F.frame e) F.η (F.pullRoots B.roots) := by
  rw [F.flat_pull]
  exact he.center_index_iff (he.twist E) (M := B.roots) (S := R.val ∩ B.roots)
    (((h.cuts E).face B).le_cut R)

include he E in
theorem liftCut_le_iff {A B : k.Interval} : F.liftCut h A ≤ F.liftCut h B ↔ A ≤ B := by
  rw [← h.flat_le_iff_le e, F.flat_liftCut h E he, F.flat_liftCut h E he,
    k.flat_le_iff_le]

include he E in
theorem pull_liftCut (A : k.Interval) : F.pullRoots (F.liftCut h A).roots = A.roots := by
  apply Set.Subset.antisymm
  · rw [← A.cut.flat_le_iff (F.frame e), F.flat_pull]
    change (k.spaces (F.frame e)).flat A ≤ _
    rw [← F.flat_liftCut h E he A]
    let B := F.liftCut h A
    have hle : (originalSystem D σ).center B.roots ≤
        (originalSystem D ρ).center (R.val ∩ B.roots) := ((h.cuts E).face B).le_cut R
    exact ((he.twist E).center_relIndex_iff he (R.val ∩ B.roots) B.roots).mp
      (by rw [Subgroup.relIndex_eq_one.mpr hle]; decide)
  · intro j hj
    exact InvariantCut.subset_closure σ (M ∪ F.pushRoots A.roots)
      (.inr ⟨j, hj, rfl⟩)

include he in
theorem present_liftCut (A : k.Interval) : ((h.cuts E).face (F.liftCut h A)).Present R := by
  rw [F.present_iff h E he, F.pull_liftCut h E he, F.flat_liftCut h E he]
  rfl

/-- Restrict a Levi by intersection with the subsystem, without requiring ellipticity. -/
def restrictCut (k : InvariantCut F.η F.T) (B : h.Interval) (E : RootInduction ρ σ S M)
    (he : InvariantFrame σ e) : k.Interval where
  roots := F.pullRoots B.roots
  contains := fun j hj => B.contains (E.subset ((F.roots j).mp hj))
  cut := by
    apply F.pull_cut
    obtain ⟨v, hv, hz⟩ := B.cut.exists_vector e
    have hm := (B.cut.flat_le_iff e).mpr B.contains hv
    have hs := ((he.center_index_iff (he.twist E) E.center_le).mp E.elliptic).le hm
    have hv' : v ∈ fixedFlat e ρ ∅ := ⟨by simp [geometricFlat, BasedDatum.roots], hs.2⟩
    exact (Set.ext hz).symm ▸ InvariantCut.of_fixed e hv'

/-- The induced Levi interval is precisely the ambient cuts of finite center index. -/
def cutEquiv (k : InvariantCut F.η F.T) (E : RootInduction ρ σ S M) (he : InvariantFrame σ e) :
    k.Interval ≃o {B : h.Interval // ((h.cuts E).face B).Present R} where
  toFun A := ⟨F.liftCut h A, F.present_liftCut h E he A⟩
  invFun B := F.restrictCut h k B.val E he
  left_inv A := InvariantCut.Interval.ext (F.pull_liftCut h E he A)
  right_inv B := by
    apply Subtype.ext
    apply (h.spaces e).injective
    exact (F.flat_liftCut h E he (F.restrictCut h k B.val E he)).trans
      ((F.present_iff h E he B.val).mp B.property).symm
  map_rel_iff' := F.liftCut_le_iff h E he

include he in
theorem liftCut_top {L : h.Interval} (hr : (h.cuts E).Admits L R) (k : InvariantCut F.η F.T) :
    F.liftCut h (⊤ : k.Interval) = L := by
  apply (h.spaces e).injective
  rw [F.flat_liftCut h E he, InvariantCut.flat, InvariantCut.Interval.roots_top, F.flat_push]
  have hu : F.pushRoots Set.univ = R.val := by
    have hh := F.push_pull Set.univ
    rw [Set.inter_univ] at hh
    exact hh
  rw [hu]
  exact ((he.center_index_iff (he.twist E) (M := L.roots) (S := R.val)
    ((h.cuts E).le_center hr)).mp ((h.cuts E).elliptic hr)).symm

include he in
theorem d_liftCut {L : h.Interval} (hr : (h.cuts E).Admits L R) (A B : k.Interval) :
    (h.spaces e).d L (F.liftCut h A) (F.liftCut h B) =
      (k.spaces (F.frame e)).d ⊤ A B := by
  have hb : (h.spaces e).flat ⊥ = (k.spaces (F.frame e)).flat ⊥ := by
    rw [InvariantCut.flat, InvariantCut.flat, InvariantCut.Interval.roots_bot,
      InvariantCut.Interval.roots_bot, F.flat_push, F.push_base]
    exact (he.center_index_iff (he.twist E) E.center_le).mp E.elliptic
  rw [← F.liftCut_top h E he hr k]
  simp only [LeviSpaces.d, F.liftCut_le_iff h E he, le_top, and_self, ite_true,
    LeviSpaces.relative, F.flat_liftCut h E he, hb]

end Langlands.Endoscopy.Weighted.InducedDatum
