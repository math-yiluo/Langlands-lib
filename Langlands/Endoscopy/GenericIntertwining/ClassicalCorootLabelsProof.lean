import Langlands.Endoscopy.GenericIntertwining.ClassicalCorootLabels
import Langlands.Endoscopy.Classical.TitsRootActionProof

/-! # Enumeration of classical coroot fibres by standard weights -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned ArthurNormalization ArtinBlocks
open scoped Classical

namespace CorootLabels

variable {k : Kind} {n : ℕ} {L : Levi k n} {a b c d r : Lattice n} {χ β : Weight n}

private def Line (k : Kind) (a : Lattice n) : Prop :=
  (∃ i, axis i = a) ∨ (∃ i, -axis i = a) ∨ (k = .symplectic ∧ a = 0)

private lemma axis_line (k : Kind) (i : Fin n) : Line k (axis i) := .inl ⟨i, rfl⟩

private lemma neg_line (ha : Line k a) : Line k (-a) := by
  rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨hs, rfl⟩
  · exact .inr (.inl ⟨i, rfl⟩)
  · rw [neg_neg]
    exact axis_line k i
  · exact .inr (.inr ⟨hs, neg_zero⟩)

private lemma mem_line : a ∈ standardLines L χ ↔ Line k a ∧ restrict L a = χ := by
  unfold standardLines
  rw [Finset.mem_filter]
  split <;> simp_all [Line, or_comm, or_left_comm]

private lemma weight_mem (L : Levi k n) (ha : Line k a) : restrict L a ∈ standardWeights L := by
  rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨_, rfl⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i)))
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i)))
  · rw [map_zero]
    exact Finset.mem_insert_self ..

private lemma decompose (hr : r ∈ positive k n) :
    ∃ i b, Line k b ∧ (axis i ≠ b ∨ k = .odd) ∧
      (∀ L : Levi k n, k ≠ .linear → L.Standard → dotProduct r L.level ≤ 2 * L.level i) ∧
      axis i + b = r := by
  rcases Coroot.positive_iff.mp hr with ⟨i, j, hij, rfl⟩ | ⟨_, i, j, hij, rfl⟩ |
    ⟨hk, i, rfl⟩ | ⟨hk, i, rfl⟩
  · refine ⟨i, -axis j, neg_line (axis_line k j), .inl ?_, ?_, (sub_eq_add_neg ..).symm⟩
    · intro he
      simpa [axis, hij.ne] using congrFun he i
    · intro L hkl hL
      have h := hL.1 _ (Coroot.positive_iff.mpr (.inr (.inl ⟨hkl, i, j, hij, rfl⟩)))
      simp only [axis, sub_dotProduct, add_dotProduct, single_dotProduct, one_mul] at h ⊢
      omega
  · refine ⟨i, axis j, axis_line k j, .inl ?_, ?_, rfl⟩
    · intro he
      simpa [axis, hij.ne] using congrFun he i
    · intro L _ hL
      have h := hL.1 _ (Coroot.positive_iff.mpr (.inl ⟨i, j, hij, rfl⟩))
      simp only [axis, sub_dotProduct, add_dotProduct, single_dotProduct, one_mul] at h ⊢
      omega
  · refine ⟨i, axis i, axis_line k i, .inr hk, ?_, rfl⟩
    intro L _ _
    simp only [axis, add_dotProduct, single_dotProduct, one_mul, two_mul, le_refl]
  · refine ⟨i, 0, .inr (.inr ⟨hk, rfl⟩), .inl ?_, ?_, add_zero _⟩
    · intro he
      simpa [axis] using congrFun he i
    · intro L _ hL
      have h := hL.1 _ hr
      simp only [axis, single_dotProduct, one_mul] at h ⊢
      omega

/- A signed indicator, used for both absolute and restricted weights. -/
private def test {ι : Type} (x t : ι → ℤ) : ℤ :=
  (if t = x then 1 else 0) - (if -t = x then 1 else 0)

private lemma test_neg {ι : Type} (x t : ι → ℤ) : test x (-t) = -test x t := by
  simp only [test, neg_neg, neg_sub]

private lemma test_zero {ι : Type} (x : ι → ℤ) : test x 0 = 0 := by
  simp [test]

private lemma match_pair {ι : Type} {x y z w : ι → ℤ} (hx : x ≠ 0) (hne : x + y ≠ 0)
    (hs : x + y = z + w) (ht : test x x + test x y = test x z + test x w) :
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  by_cases hz : z = x
  · subst z
    exact .inl ⟨rfl, add_left_cancel hs⟩
  by_cases hw : w = x
  · subst w
    rw [add_comm z] at hs
    exact .inr ⟨rfl, add_left_cancel hs⟩
  have hxx : -x ≠ x := by
    intro h
    apply hx
    funext i
    have hi := congrFun h i
    simp only [Pi.neg_apply, Pi.zero_apply] at *
    omega
  have hy : -y ≠ x := fun h => hne (by rw [← h, neg_add_cancel])
  simp only [test, ite_eq_right hxx, ite_eq_right hy, ite_eq_right hz, ite_eq_right hw] at ht
  split_ifs at ht <;> omega

private def probe {ι : Type} (f : Lattice n →+ (ι → ℤ)) (x : ι → ℤ) : Lattice n :=
  fun i => test x (f (axis i))

private lemma dot_probe {ι : Type} (f : Lattice n →+ (ι → ℤ)) (x : ι → ℤ) (ha : Line k a) :
    dotProduct a (probe f x) = test x (f a) := by
  rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨_, rfl⟩
  · simp [axis, single_dotProduct, probe]
  · rw [neg_dotProduct, map_neg, test_neg]
    simp [axis, single_dotProduct, probe]
  · rw [zero_dotProduct, map_zero, test_zero]

private lemma abs_match (ha : Line k a) (hb : Line k b) (hc : Line k c) (hd : Line k d)
    (h₁ : a ≠ 0) (h₂ : a + b ≠ 0) (hs : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  apply match_pair h₁ h₂ hs
  let f := AddMonoidHom.id (Lattice n)
  have ht := congrArg (fun z => dotProduct z (probe f a)) hs
  simp only [add_dotProduct, dot_probe f a ha, dot_probe f a hb, dot_probe f a hc,
    dot_probe f a hd] at ht
  exact ht

private lemma eval (r : Lattice n) {y : Lattice n} (hy : y ∈ L.splitCenter) :
    restrict L r y = dotProduct r y := ite_eq_left hy

private lemma levi_zero (hr : r ∈ L.pos) : restrict L r = 0 := by
  funext y
  by_cases hy : y ∈ L.splitCenter
  · exact (eval r hy).trans (hy.2 r hr)
  · exact ite_eq_right hy

private lemma invariant (L : Levi k n) (a : Lattice n) :
    restrict L (L.galois.act a) = restrict L a := by
  funext y
  by_cases hy : y ∈ L.splitCenter
  · rw [eval _ hy, eval _ hy]
    simpa only [hy.1] using L.galois.dotProduct_act a y
  · exact (ite_eq_right hy).trans (ite_eq_right hy).symm

private lemma central (L : Levi k n) (χ : Weight n) : probe (restrict L) χ ∈ L.splitCenter := by
  constructor
  · funext j
    obtain ⟨i, rfl⟩ := L.galois.perm.surjective j
    have h := congrArg (test χ) (invariant L (axis i))
    rw [Coroot.act_axis] at h
    cases hf : L.galois.flip i <;> simp [Signed.act, probe, hf, test_neg] at h ⊢ <;> omega
  · intro r hr
    obtain ⟨i, b, hb, _, _, rfl⟩ := decompose (Finset.mem_filter.mp hr).1
    have h := levi_zero hr
    rw [map_add] at h
    rw [add_dotProduct, dot_probe _ _ (axis_line k i), dot_probe _ _ hb,
      eq_neg_of_add_eq_zero_right h, test_neg, add_neg_cancel]

private lemma rel_match (ha : Line k a) (hb : Line k b) (hc : Line k c) (hd : Line k d)
    (h₁ : restrict L a ≠ 0) (h₂ : restrict L a + restrict L b ≠ 0)
    (hs : restrict L a + restrict L b = restrict L c + restrict L d) :
    (restrict L a = restrict L c ∧ restrict L b = restrict L d) ∨
    (restrict L a = restrict L d ∧ restrict L b = restrict L c) := by
  apply match_pair h₁ h₂ hs
  have ht := congrFun hs (probe (restrict L) (restrict L a))
  have hy := central L (restrict L a)
  simp only [Pi.add_apply, eval _ hy, dot_probe _ _ ha, dot_probe _ _ hb, dot_probe _ _ hc,
    dot_probe _ _ hd] at ht
  exact ht

private def Root (k : Kind) (a : Lattice n) : Prop :=
  a ∈ positive k n ∨ -a ∈ positive k n

private lemma sum_root (hk : k ≠ .linear) (i j : Fin n)
    (h : axis i ≠ axis j ∨ k = .odd) : axis i + axis j ∈ positive k n := by
  apply Coroot.positive_iff.mpr
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact .inr (.inl ⟨hk, i, j, hij, rfl⟩)
  · exact .inr (.inr (.inl ⟨h.resolve_left (not_not.mpr rfl), i, rfl⟩))
  · exact .inr (.inl ⟨hk, j, i, hji, add_comm ..⟩)

private lemma diff_root (k : Kind) (i j : Fin n) (hne : axis i + -axis j ≠ 0) :
    Root k (axis i + -axis j) := by
  rw [← sub_eq_add_neg] at hne ⊢
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact .inl (Coroot.positive_iff.mpr (.inl ⟨i, j, hij, rfl⟩))
  · exact (hne (sub_self _)).elim
  · rw [Root, neg_sub]
    exact .inr (Coroot.positive_iff.mpr (.inl ⟨j, i, hji, rfl⟩))

private lemma single_root (hk : k = .symplectic) (ha : Line k a) (hne : a ≠ 0) : Root k a := by
  rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨_, rfl⟩
  · exact .inl (Coroot.positive_iff.mpr (.inr (.inr (.inr ⟨hk, i, rfl⟩))))
  · rw [Root, neg_neg]
    exact .inr (Coroot.positive_iff.mpr (.inr (.inr (.inr ⟨hk, i, rfl⟩))))
  · exact (hne rfl).elim

private lemma root (hk : k ≠ .linear) (ha : Line k a) (hb : Line k b)
    (hne : a + b ≠ 0) (had : a ≠ b ∨ k = .odd) : Root k (a + b) := by
  rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨hs, rfl⟩
  · rcases hb with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨hs, rfl⟩
    · exact .inl (sum_root hk i j had)
    · exact diff_root k i j hne
    · rw [add_zero] at hne ⊢
      exact single_root hs (axis_line k i) hne
  · rcases hb with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨hs, rfl⟩
    · rw [add_comm] at hne ⊢
      exact diff_root k j i hne
    · right
      rw [← neg_add, neg_neg]
      exact sum_root hk i j (by simpa using had)
    · rw [add_zero] at hne ⊢
      exact single_root hs (neg_line (axis_line k i)) hne
  · rw [zero_add] at hne ⊢
    exact single_root hs hb hne

private lemma level_central (hL : L.Standard) : L.level ∈ L.splitCenter :=
  ⟨hL.2.2, fun _ hr => (Finset.mem_filter.mp hr).2⟩

private lemma sign_iff : squareSign k = 1 ↔ k = .odd := by
  cases k <;> norm_num [squareSign]

private lemma nonzero {r : Lattice n} (he : restrict L r = β) (hn : β ≠ 0) : r ≠ 0 :=
  fun h => hn (he.symm.trans (by rw [h, map_zero]))

private lemma line_sum (hk : k ≠ .linear) (hL : L.Standard) (hp : 0 < β L.level)
    (ha : Line k a) (hb : Line k b) (he : restrict L a + restrict L b = β)
    (had : a ≠ b ∨ k = .odd) : a + b ∈ lines L β := by
  rw [← map_add] at he
  have h : 0 < dotProduct (a + b) L.level := by rwa [← eval _ (level_central hL), he]
  refine Finset.mem_filter.mpr ⟨?_, he⟩
  have hn : a + b ≠ 0 := by
    intro hz
    rw [hz, zero_dotProduct] at h
    exact (lt_irrefl 0 h)
  rcases root hk ha hb hn had with ht | ht
  · exact ht
  · have h' := hL.1 _ ht
    rw [neg_dotProduct] at h'
    omega

/-- Every absolute coroot above the chosen sum has a decomposition in the
specified order of the two restricted weights. -/
private lemma ordered {z : Lattice n} (ha : Line k a) (hb : Line k b)
    (h₁ : restrict L a ≠ 0) (h₂ : β ≠ 0) (he : restrict L a + restrict L b = β)
    (hz : z ∈ lines L β) :
    ∃ c ∈ standardLines L (restrict L a), ∃ d ∈ standardLines L (restrict L b),
      (c ≠ d ∨ k = .odd) ∧ c + d = z := by
  obtain ⟨hr, hz'⟩ := Finset.mem_filter.mp hz
  obtain ⟨i, d, hd, had, _, rfl⟩ := decompose hr
  rw [map_add] at hz'
  rcases rel_match ha hb (axis_line k i) hd h₁ (he.symm ▸ h₂)
      (he.trans hz'.symm) with ⟨hi, hd'⟩ | ⟨hd', hi⟩
  · exact ⟨_, mem_line.mpr ⟨axis_line k i, hi.symm⟩, _, mem_line.mpr ⟨hd, hd'.symm⟩, had, rfl⟩
  · exact ⟨_, mem_line.mpr ⟨hd, hd'.symm⟩, _, mem_line.mpr ⟨axis_line k i, hi.symm⟩,
      had.imp_left Ne.symm, add_comm ..⟩

private lemma square (hk : k ≠ .linear) (hL : L.Standard) (hp : 0 < β L.level)
    (ha : Line k a) (hb : Line k b) (h₁ : restrict L a ≠ 0) (h₂ : β ≠ 0)
    (he : restrict L a + restrict L b = β) (hab : restrict L b = restrict L a) :
    SquareLabels (squareSign k) (standardLines L (restrict L a)) (lines L β) := by
  have hw : restrict L a + restrict L a = β := by rwa [hab] at he
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy had
    obtain ⟨hx', ex⟩ := mem_line.mp hx
    obtain ⟨hy', ey⟩ := mem_line.mp hy
    exact line_sum hk hL hp hx' hy' (by rw [ex, ey, hw]) (had.imp_right sign_iff.mp)
  · intro z hz
    obtain ⟨x, hx, y, hy, had, eq⟩ := ordered ha hb h₁ h₂ he hz
    rw [hab] at hy
    exact ⟨x, hx, y, hy, had.imp_right sign_iff.mpr, eq⟩
  · intro x hx y hy u hu v hv hxy
    obtain ⟨hx', ex⟩ := mem_line.mp hx
    obtain ⟨hy', ey⟩ := mem_line.mp hy
    exact abs_match hx' hy' (mem_line.mp hu).1 (mem_line.mp hv).1 (nonzero ex h₁)
      (nonzero (by rw [map_add, ex, ey, hw]) h₂) hxy

private lemma neg_mem {x : Lattice n} :
    -x ∈ standardLines L (-χ) ↔ x ∈ standardLines L χ := by
  rw [mem_line, mem_line, map_neg, neg_inj]
  exact and_congr ⟨fun h => by simpa only [neg_neg] using neg_line h, neg_line⟩ Iff.rfl

private lemma difference (hk : k ≠ .linear) (hL : L.Standard) (hp : 0 < β L.level)
    (ha : Line k a) (hb : Line k b) (h₁ : restrict L a ≠ 0) (h₂ : β ≠ 0)
    (he : restrict L a + restrict L b = β) (hab : restrict L b ≠ restrict L a) :
    DifferenceLabels (standardLines L (restrict L a)) (standardLines L (-restrict L b))
      (lines L β) := by
  have second {y : Lattice n} (h : y ∈ standardLines L (-restrict L b)) :
      Line k (-y) ∧ restrict L (-y) = restrict L b := by
    obtain ⟨hy, ey⟩ := mem_line.mp h
    exact ⟨neg_line hy, by rw [map_neg, ey, neg_neg]⟩
  constructor
  · intro x hx y hy
    obtain ⟨hx', ex⟩ := mem_line.mp hx
    obtain ⟨hy', ey⟩ := second hy
    rw [sub_eq_add_neg]
    refine line_sum hk hL hp hx' hy' (by rw [ex, ey, he]) (.inl ?_)
    intro h
    exact hab (ey.symm.trans ((congrArg (restrict L) h.symm).trans ex))
  · intro z hz
    obtain ⟨x, hx, y, hy, _, eq⟩ := ordered ha hb h₁ h₂ he hz
    refine ⟨(⟨x, hx⟩, ⟨-y, neg_mem.mpr hy⟩), ?_, ?_⟩
    · exact (sub_neg_eq_add x y).trans eq
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ huv
      change u - v = z at huv
      rw [sub_eq_add_neg] at huv
      obtain ⟨hx', ex⟩ := mem_line.mp hx
      obtain ⟨hy', ey⟩ := mem_line.mp hy
      obtain ⟨hu', eu⟩ := mem_line.mp hu
      obtain ⟨hv', ev⟩ := second hv
      have hn : x + y ≠ 0 := nonzero (by rw [map_add, ex, ey, he]) h₂
      rcases abs_match hx' hy' hu' hv' (nonzero ex h₁) hn (eq.trans huv.symm) with
        ⟨hxu, hyv⟩ | ⟨_, hyu⟩
      · exact Prod.ext (Subtype.ext hxu.symm) (Subtype.ext (by simp only [hyv, neg_neg]))
      · exact (hab (ey.symm.trans ((congrArg (restrict L) hyu).trans eu))).elim

end CorootLabels

open CorootLabels

theorem classicalCorootLabels : ClassicalCorootLabelsStatement := by
  intro k n L hk hL β hβ
  obtain ⟨hne, him⟩ := Finset.mem_erase.mp hβ
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp him
  refine ⟨hne, Finset.mem_image_of_mem _ (Finset.mem_union_left _ hr), ?_⟩
  have hp : 0 < dotProduct r L.level := lt_of_le_of_ne (hL.1 r hr)
    (fun h => hne (levi_zero (Finset.mem_filter.mpr ⟨hr, h.symm⟩)))
  have hp' : 0 < restrict L r L.level := by rwa [eval _ (level_central hL)]
  obtain ⟨i, b, hb, _, hle, rfl⟩ := decompose hr
  have hi : 0 < L.level i := by
    have := hle L hk hL
    omega
  have ha := axis_line k i
  have h₁ : restrict L (axis i) ≠ 0 := by
    intro h
    have he := congrFun h L.level
    rw [eval _ (level_central hL), axis, single_dotProduct, one_mul, Pi.zero_apply] at he
    exact hi.ne he.symm
  refine ⟨_, weight_mem L ha, _, weight_mem L (neg_line hb), ?_, ⟨i, hi, rfl⟩, ?_, ?_⟩
  · rw [map_add, map_neg, sub_neg_eq_add]
  · rw [map_neg]
    intro h
    exact difference hk hL hp' ha hb h₁ hne (map_add ..).symm (fun e => h (congrArg Neg.neg e))
  · rw [map_neg, neg_inj]
    exact square hk hL hp' ha hb h₁ hne (map_add ..).symm
end Langlands.Endoscopy.GenericIntertwining
