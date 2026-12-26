import Langlands.Endoscopy.GenericIntertwining.UnitaryCorootLabels
import Langlands.Endoscopy.GenericIntertwining.UnitaryBlockGeometryProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalCentralBlocksProof
import Langlands.Endoscopy.Classical.TitsMatrixProof

/-! # Recovering the two endpoints of a restricted unitary coroot -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned ArthurNormalization CentralBlocks
open SplitBC (Family size Index blockPos middlePos cutLabel cutLabel_monotone cutLabel_isSelfDual)
open SplitBC.LeviBlocks Unitary
open EvenOrthogonal (Cuts)
open scoped Classical

namespace UnitaryBlocks.Coroot
variable {b : Family} {n : ℕ} {c : Cuts n}

private abbrev wt (b : Family) {n : ℕ} (c : Cuts n) (j : Index b n) :=
  restrict (level b c) (axis j)

private theorem pos {r : ℕ} (x : Lattice r) :
    x ∈ positive .linear r ↔ ∃ i j : Fin r, i < j ∧ axis i - axis j = x := by
  simp [positive,Finset.mem_image]

private theorem descent_diff (i j : Index b n) :
    (level b c).galois.act (axis i - axis j) = axis j.rev - axis i.rev := by
  funext k
  change -((axis i - axis j) k.rev) = _
  simp only [Pi.sub_apply,neg_sub,axis,Pi.single_apply]
  simp [Fin.rev_eq_iff]

private theorem unique {i j k l : Fin n} (h : i < j) (h' : k < l)
    (he : axis i - axis j = axis k - axis l) : i = k ∧ j = l := by
  have he' : (i,j) = (k,l) := diffs_injOn (mem_pairs.mpr h) (mem_pairs.mpr h') he
  exact Prod.mk.inj he'

private theorem neg_pos {i : Index b n} (hi : cutLabel b c i < 0) :
    ∃ (k : c.ends) (j : Fin (c.width k)), blockPos b c k j = i := by
  obtain ⟨u,rfl⟩ := cellPos_surjective c i
  rcases u with ⟨k,j⟩ | j | ⟨k,j⟩
  · exact ⟨k,j,rfl⟩
  · rw [cellPos,cutLabel_middlePos] at hi
    exact (lt_irrefl _ hi).elim
  · rw [cellPos,cutLabel_rev_blockPos] at hi
    change -key c k < 0 at hi
    have := key_neg c k.property
    omega

private theorem select {β : Weight (size b n)} (hβ : β ∈ positiveWeights (level b c)) :
    β ≠ 0 ∧ β ∈ restrictedCoroots (level b c) ∧
    ∃ (k : c.ends) (j : Fin (c.width k)) (d : Index b n),
      cutLabel b c (blockPos b c k j) < cutLabel b c d ∧
      β = wt b c (blockPos b c k j) - wt b c d := by
  obtain ⟨hn,him⟩ := Finset.mem_erase.mp hβ
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp him
  refine ⟨hn,Finset.mem_image_of_mem _ (Finset.mem_union_left _ hr),?_⟩
  obtain ⟨i,j,hij,rfl⟩ := (pos _).mp hr
  rw [map_sub] at hn ⊢
  have hlt : cutLabel b c i < cutLabel b c j :=
    lt_of_le_of_ne (cutLabel_monotone c hij.le) fun h => hn (sub_eq_zero.mpr ((weight_label i j).mpr h))
  by_cases hi : cutLabel b c i < 0
  · obtain ⟨k,t,rfl⟩ := neg_pos hi
    exact ⟨k,t,j,hlt,rfl⟩
  · have hj : cutLabel b c j.rev < 0 := by rw [cutLabel_isSelfDual c]; omega
    obtain ⟨k,t,he⟩ := neg_pos hj
    refine ⟨k,t,i.rev,?_,?_⟩
    · rw [he,cutLabel_isSelfDual c,cutLabel_isSelfDual c]; omega
    · rw [he,wt,wt,weight_rev,weight_rev,neg_sub_neg]

variable {a d : Index b n}

private theorem probe (a i : Index b n) :
    wt b c i (block (level b c) a) =
      (if wt b c i = wt b c a then 1 else 0) - (if wt b c i = -wt b c a then 1 else 0) := by
  have he : wt b c i (block (level b c) a) = block (level b c) a i := by
    simp only [wt,restrict,AddMonoidHom.coe_mk,ZeroHom.coe_mk,block_mem,↓reduceIte,
      axis,single_dotProduct,one_mul]
  rw [he,block,← coord_rev,wt,wt,← weight_rev,coord_label,coord_label,weight_label,weight_label]

private theorem endpoints (ha : cutLabel b c a < 0) (had : cutLabel b c a < cutLabel b c d)
    {i j : Index b n} (h : wt b c i - wt b c j = wt b c a - wt b c d) :
    (wt b c i = wt b c a ∧ wt b c j = wt b c d) ∨
    (wt b c i = -wt b c d ∧ wt b c j = -wt b c a) := by
  by_cases hi : wt b c i = wt b c a
  · rw [hi] at h
    exact .inl ⟨hi,sub_right_injective h⟩
  by_cases hj : wt b c j = -wt b c a
  · right
    refine ⟨?_,hj⟩
    rw [hj,sub_neg_eq_add,sub_eq_add_neg,add_comm] at h
    exact add_left_cancel h
  have he := congrFun h (block (level b c) a)
  have hne : wt b c a ≠ -wt b c a := by
    unfold wt
    rw [← weight_rev,Ne,weight_label,cutLabel_isSelfDual c]
    omega
  have hda : wt b c d ≠ wt b c a := fun h => had.ne ((weight_label d a).mp h).symm
  simp only [Pi.sub_apply,probe,hi,hj,hne,hda,↓reduceIte] at he
  split_ifs at he <;> omega

private theorem fiber_eq {χ : Weight (size b n)} (i : ↥(fiber (level b c) χ)) :
    wt b c i.val = χ := (Finset.mem_filter.mp i.property).2

private def entry {χ : Weight (size b n)} (i : Index b n) (h : wt b c i = χ) :
    ↥(fiber (level b c) χ) := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

private theorem earlier (had : cutLabel b c a < cutLabel b c d) {i j : Index b n}
    (hi : wt b c i = wt b c a) (hj : wt b c j = wt b c d) : i < j := by
  have he := (weight_label i a).mp hi
  have hf := (weight_label j d).mp hj
  exact lt_of_not_ge fun h => had.not_ge (he ▸ hf ▸ cutLabel_monotone c h)

private theorem wtRev (i : Index b n) : wt b c i.rev = -wt b c i := weight_rev i

private theorem diffWt (i j : Index b n) :
    restrict (level b c) (axis i - axis j) = wt b c i - wt b c j := map_sub ..

private theorem mixed (ha : cutLabel b c a < 0) (had : cutLabel b c a < cutLabel b c d)
    (hne : wt b c d ≠ -wt b c a) :
    InducedLabels (level b c) (wt b c a) (wt b c d) (wt b c a - wt b c d) := by
  let I := ↥(fiber (level b c) (wt b c a))
  let J := ↥(fiber (level b c) (wt b c d))
  let R := lines (level b c) (wt b c a - wt b c d)
  have lt (i : I) (j : J) : i.val < j.val := earlier had (fiber_eq i) (fiber_eq j)
  let f : Bool × (I × J) → ↥R := fun p => match p with
    | (false,i,j) => ⟨axis i.val - axis j.val,Finset.mem_filter.mpr
        ⟨(pos _).mpr ⟨_,_,lt i j,rfl⟩,by rw [diffWt,fiber_eq i,fiber_eq j]⟩⟩
    | (true,i,j) => ⟨axis j.val.rev - axis i.val.rev,Finset.mem_filter.mpr
        ⟨(pos _).mpr ⟨_,_,Fin.rev_lt_rev.mpr (lt i j),rfl⟩,by
          rw [diffWt,wtRev,wtRev,fiber_eq i,fiber_eq j,neg_sub_neg]⟩⟩
  have not_flip (i : I) (j : J) : j.val ≠ i.val.rev := by
    intro e
    apply hne
    rw [← fiber_eq j,← fiber_eq i,e,wtRev]
  have hin : Function.Injective f := by
    rintro ⟨a₁,i,j⟩ ⟨a₂,k,l⟩ h
    have he := congrArg Subtype.val h
    cases a₁ <;> cases a₂
    · obtain ⟨h₁,h₂⟩ := unique (lt i j) (lt k l) he
      rw [show i = k from Subtype.ext h₁,show j = l from Subtype.ext h₂]
    · exact (not_flip k j (unique (lt i j) (Fin.rev_lt_rev.mpr (lt k l)) he).2).elim
    · exact (not_flip i l (unique (lt k l) (Fin.rev_lt_rev.mpr (lt i j)) he.symm).2).elim
    · obtain ⟨h₁,h₂⟩ := unique (Fin.rev_lt_rev.mpr (lt i j)) (Fin.rev_lt_rev.mpr (lt k l)) he
      rw [show i = k from Subtype.ext (Fin.rev_injective h₂),
        show j = l from Subtype.ext (Fin.rev_injective h₁)]
  have hsur : Function.Surjective f := by
    rintro ⟨r,hr⟩
    obtain ⟨hp,hw⟩ := Finset.mem_filter.mp hr
    obtain ⟨i,j,_,rfl⟩ := (pos _).mp hp
    rw [map_sub] at hw
    rcases endpoints ha had hw with ⟨hi,hj⟩ | ⟨hi,hj⟩
    · exact ⟨(false,entry i hi,entry j hj),rfl⟩
    · have hi' : wt b c i.rev = wt b c d := by rw [wtRev,hi,neg_neg]
      have hj' : wt b c j.rev = wt b c a := by rw [wtRev,hj,neg_neg]
      refine ⟨(true,entry j.rev hj',entry i.rev hi'),Subtype.ext ?_⟩
      change axis i.rev.rev - axis j.rev.rev = _
      rw [Fin.rev_rev,Fin.rev_rev]
  refine ⟨Equiv.ofBijective f ⟨hin,hsur⟩,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  rintro (_|_) i j
  · exact (descent_diff _ _).symm
  · change axis i.val - axis j.val = (level b c).galois.act (axis j.val.rev - axis i.val.rev)
    rw [descent_diff,Fin.rev_rev,Fin.rev_rev]

private theorem asai (ha : cutLabel b c a < 0) (had : cutLabel b c a < cutLabel b c d)
    (he : wt b c d = -wt b c a) :
    AsaiLabels (level b c) (wt b c a) (wt b c a - wt b c d) := by
  let I := ↥(fiber (level b c) (wt b c a))
  let R := lines (level b c) (wt b c a - wt b c d)
  have rev (i : I) : wt b c i.val.rev = wt b c d := by rw [wtRev,fiber_eq i,he]
  have lt (i j : I) : i.val < j.val.rev := earlier had (fiber_eq i) (rev j)
  let f : I × I → ↥R := fun p => ⟨axis p.1.val - axis p.2.val.rev,Finset.mem_filter.mpr
    ⟨(pos _).mpr ⟨_,_,lt p.1 p.2,rfl⟩,by rw [diffWt,fiber_eq p.1,rev p.2]⟩⟩
  have hin : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    obtain ⟨h₁,h₂⟩ := unique (lt i j) (lt k l) (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext h₁) (Subtype.ext (Fin.rev_injective h₂))
  have hsur : Function.Surjective f := by
    rintro ⟨r,hr⟩
    obtain ⟨hp,hw⟩ := Finset.mem_filter.mp hr
    obtain ⟨i,j,_,rfl⟩ := (pos _).mp hp
    rw [map_sub] at hw
    have hp' : wt b c i = wt b c a ∧ wt b c j = -wt b c a := by
      simpa only [he,neg_neg,or_self] using endpoints ha had hw
    have hj : wt b c j.rev = wt b c a := by rw [wtRev,hp'.2,neg_neg]
    refine ⟨(entry i hp'.1,entry j.rev hj),Subtype.ext ?_⟩
    change axis i - axis j.rev.rev = _
    rw [Fin.rev_rev]
  refine ⟨Equiv.ofBijective f ⟨hin,hsur⟩,fun _ _ => rfl,?_⟩
  intro i j
  change axis j.val - axis i.val.rev = (level b c).galois.act (axis i.val - axis j.val.rev)
  rw [descent_diff,Fin.rev_rev]

end UnitaryBlocks.Coroot
open UnitaryBlocks.Coroot

theorem unitaryCorootLabels : UnitaryCorootLabelsStatement := by
  intro b n c L β hβ
  obtain ⟨hn,hr,k,j,d,had,h⟩ := UnitaryBlocks.Coroot.select hβ
  have ha : cutLabel b c (blockPos b c k j) < 0 := by rw [cutLabel_blockPos]; exact key_neg c k.property
  have mem (i : Index b n) : wt b c i ∈ standardWeights L :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  refine ⟨hn,hr,k,j,mem _,wt b c d,mem _,h,?_,?_⟩
  · rw [h]; exact mixed ha had
  · rw [h]; exact asai ha had

end Langlands.Endoscopy.GenericIntertwining
