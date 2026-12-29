import Langlands.Endoscopy.TwistedAubert.ReversedColumns
import Langlands.Representation.Geometric.PadicParabolicBruhatProof

/-! # Whole column orbits over a symmetric coarse parabolic -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Geometric Induction Aubert.ActualCutComplex
universe u w

section Projection
variable {G : Type u} [Group G] {P M Q : Subgroup G}

theorem coarse_orbit_of_mem (hle : P ≤ M) {g a : G}
    (h : quotientMap P a ∈ cosetOrbit P Q g) : quotientMap M a ∈ cosetOrbit M Q g := by
  rw [quotientMap_mem_cosetOrbit_iff] at h ⊢
  obtain ⟨p,hp,q,hq,e⟩ := DoubleCoset.eq.mp h
  exact DoubleCoset.eq.mpr ⟨p,hle hp,q,hq,e⟩

end Projection

namespace ColumnOrbits
variable {n r : ℕ} {B C M : BlockShape n} {P : PairSizes n r}
    {σ : Equiv.Perm (Fin B.length)} (L : ColumnOrbits B σ P)

/-- A reflected coarse block opposite a paired column contains only that
column's partner. The fixed columns are allowed to share a block. -/
def Isolates (M : BlockShape n) : Prop :=
  ∀ i b a a', blockIndex B a = L.index (.inl (i,b)) →
    blockIndex M a' = (blockIndex M a).rev → blockIndex B a' = L.index (.inl (i,!b))

/-- The placements on both sides agree after reflection on all two-element orbits. -/
def Aligned (x y : RowAssignment B C) : Prop :=
  ∀ i b, y.val (L.index (.inl (i,!b))) = (x.val (L.index (.inl (i,b)))).rev

variable {L}

theorem Isolates.same (h : L.Isolates M) (hM : M.reverse = M)
    (i : Fin r) (b : Bool) (a a' : Fin n) (ha : blockIndex B a = L.index (.inl (i,b)))
    (he : blockIndex M a' = blockIndex M a) : blockIndex B a' = L.index (.inl (i,b)) := by
  have hb := h i b a a.rev ha (RowOrbits.block_rev hM a)
  have hc := h i (!b) a.rev a' hb (by rw [RowOrbits.block_rev hM,Fin.rev_rev,he])
  rwa [Bool.not_not] at hc

theorem Isolates.fixed_label (h : L.Isolates M) (hM : M.reverse = M)
    (x : RowAssignment B C) (hx : ∀ i, x.val (σ i) = (x.val i).rev)
    (a a' : Fin n) (he : blockIndex M a' = blockIndex M a) :
    x.val (blockIndex B a') = x.val (blockIndex B a) := by
  obtain ⟨(⟨i,b⟩|j),ha⟩ := L.index.surjective (blockIndex B a)
  · rw [h.same hM i b a a' ha.symm he,ha]
  obtain ⟨(⟨i,b⟩|k),ha'⟩ := L.index.surjective (blockIndex B a')
  · rw [h.same hM i b a' a ha'.symm he.symm,ha']
  have hj := hx (L.index (.inr j))
  have hk := hx (L.index (.inr k))
  rw [L.fixed,ha] at hj
  rw [L.fixed,ha'] at hk
  have hj' := congrArg Fin.val hj
  have hk' := congrArg Fin.val hk
  rw [Fin.val_rev] at hj' hk'
  apply Fin.ext
  omega

theorem Isolates.aligned (h : L.Isolates M) (hM : M.reverse = M) (hC : C.reverse = C)
    (x y : RowAssignment B C)
    (he : DoubleCoset.mk (blockWeyl C) (blockWeyl M)
        (Fin.revPerm * x.cell.val.val * Fin.revPerm) =
      DoubleCoset.mk (blockWeyl C) (blockWeyl M) y.cell.val.val) : L.Aligned x y := by
  obtain ⟨c,hc,d,hd,hdc⟩ := DoubleCoset.eq.mp he
  intro i b
  let j := L.index (.inl (i,!b))
  let a := B.index j ⟨0,B.positive j⟩
  have ha : blockIndex B a = j := blockIndex_index _ _ _
  have hb := h i (!b) a (d a).rev ha (by rw [RowOrbits.block_rev hM,hd])
  rw [Bool.not_not] at hb
  change y.val j = _
  rw [← ha,← y.cell_label,hdc]
  change blockIndex C (c (x.cell.val.val (d a).rev).rev) = _
  rw [hc,RowOrbits.block_rev hC,x.cell_label,hb]

set_option maxHeartbeats 800000 in
/-- A fixed whole cell is the full inverse image of its coarse orbit. -/
theorem Isolates.fixed_orbit (h : L.Isolates M) (hM : M.reverse = M)
    {p : ℕ} [Fact p.Prime] (E : PadicField.{u} p) (hn : 0 < n)
    (hle : B.parabolic E.Carrier ≤ M.parabolic E.Carrier)
    (x : RowAssignment B C) (hx : ∀ i, x.val (σ i) = (x.val i).rev)
    (a : GeneralLinear n E.Carrier) :
    quotientMap (B.parabolic E.Carrier) a ∈ cosetOrbit (B.parabolic E.Carrier)
      (C.parabolic E.Carrier) (permutation n E.Carrier x.cell.val.val) ↔
    quotientMap (M.parabolic E.Carrier) a ∈ cosetOrbit (M.parabolic E.Carrier)
      (C.parabolic E.Carrier) (permutation n E.Carrier x.cell.val.val) := by
  refine ⟨coarse_orbit_of_mem hle, fun ha => ?_⟩
  obtain ⟨w,hw⟩ := padicBruhatMatrixExistence p E n hn B C a
  have hw' := coarse_orbit_of_mem hle ((quotientMap_mem_cosetOrbit_iff _ _ _ _).mpr hw)
  rw [quotientMap_mem_cosetOrbit_iff] at ha hw' ⊢
  refine Eq.trans ?_ hw
  apply inverse_permutation_doubleCoset_eq_of_weyl_eq
  apply (x.coset_eq_iff w).mpr
  have hcos := weyl_doubleCoset_eq_of_inverse_permutation_eq M C (ha.trans hw'.symm)
  obtain ⟨c,hc,d,hd,rfl⟩ := DoubleCoset.eq.mp hcos
  intro k
  exact (hc _).trans ((x.cell_label _).trans (h.fixed_label hM x hx k (d k) (hd k)))

variable {E : Type u} [Field E] {K : Type w} [Field K] [Algebra K E]
    (c : E ≃ₐ[K] E) (hc : c * c = 1)

/-- Intersection after projection forces agreement on every outer pair. -/
theorem Isolates.aligned_of_intersection (h : L.Isolates M) (hM : M.reverse = M)
    (hC : C.reverse = C) (hle : B.parabolic E ≤ M.parabolic E)
    (x y : RowAssignment B C) (a b : GeneralLinear n E)
    (ha : quotientMap (B.parabolic E) a ∈ cosetOrbit (B.parabolic E) (C.parabolic E)
      (permutation n E x.cell.val.val))
    (hb : quotientMap (B.parabolic E) b ∈ cosetOrbit (B.parabolic E) (C.parabolic E)
      (permutation n E y.cell.val.val))
    (he : quotientMap (M.parabolic E) (glTwist c n hc a) = quotientMap (M.parabolic E) b) :
    L.Aligned x y := by
  have ha' := twist_orbit c hc hM hC _ a (coarse_orbit_of_mem hle ha)
  have hb' := coarse_orbit_of_mem hle hb
  rw [he] at ha'
  rw [quotientMap_mem_cosetOrbit_iff] at ha' hb'
  exact h.aligned hM hC x y (weyl_doubleCoset_eq_of_inverse_permutation_eq M C
    (ha'.trans hb'.symm))

end ColumnOrbits
end Langlands.Endoscopy.TwistedAubert
