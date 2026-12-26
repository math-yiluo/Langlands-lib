import Langlands.Endoscopy.GenericIntertwining.RelativeInversions
import Langlands.Endoscopy.GenericIntertwining.ClassicalFoldProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalOrbitFibreProof
import Langlands.Endoscopy.Classical.TitsRootActionProof

/-! # Transport from the source to the middle chamber -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned
open CoTempered.WeylInversions (move)
open scoped Classical Pointwise

universe d

namespace RelativeInversions

private theorem reindex {T : Type*} [AddCommGroup T] [DecidableEq T]
    (P : Path T) (S S' S'' : Finset T) (u v w j : T → T) (f : T → ℂˣ)
    (h₁ : P.P₁ = S) (h₂ : P.P₂ = S') (h₃ : P.P₃ = S'')
    (hu : ∀ x, P.w₁ x = u x) (hv : ∀ x, P.w₂ x = v x) (hw : ∀ x, v (u x) = w x)
    (hj : ∀ x, j (u x) = x) (hs : ∀ y ∈ S', ∃ x ∈ S ∪ -S, u x = y) :
    (∏ x ∈ P.first, f x) = ∏ x ∈ inverted S S' u, f x ∧
    (∏ x ∈ P.second, f x) = ∏ x ∈ inverted S' S'' v, (f ∘ j) x ∧
    (∏ x ∈ P.direct, f x) = ∏ x ∈ inverted S S'' w, f x := by
  refine ⟨Finset.prod_congr ?_ (fun _ _ => rfl), ?_, Finset.prod_congr ?_ (fun _ _ => rfl)⟩
  · ext x
    simp only [Path.first, inverted, h₁, h₂, hu, Finset.mem_filter, Finset.mem_union]
    tauto
  · have mem (x : T) : x ∈ P.second ↔ x ∈ S ∪ -S ∧ u x ∈ inverted S' S'' v := by
      simp only [Path.second, h₁, h₂, h₃, hu, hv, inverted, Finset.mem_filter]
    refine Finset.prod_bij (fun x _ => u x) (fun x hx => ((mem x).mp hx).2)
      (fun _ _ _ _ he => (Function.LeftInverse.injective hj) he) ?_
      (fun x _ => by simp only [Function.comp_apply, hj])
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hs y (Finset.mem_filter.mp hy).1
    exact ⟨x,(mem x).mpr ⟨hx,hy⟩,rfl⟩
  · ext x
    simp only [Path.direct, inverted, h₁, h₃, hu, hv, hw, Finset.mem_filter, Finset.mem_union]
    tauto

variable {k : Kind} {n : ℕ} {L M : Levi k n} {a : Signed n}

private theorem transport_move {u : Weight n →+ Weight n} (h : Transport L M a u)
    (β : Weight n) : u β = move a β := by
  funext y
  simpa only [move, Signed.act_inverse_act] using h.eval β (a.inverse.act y)

private theorem move_comp (a b : Signed n) (β : Weight n) :
    move b (move a β) = move (b.comp a) β := by
  funext y
  obtain ⟨x,rfl⟩ := (rootAction n (b.comp a)).2.2.2.2.1.2 y
  unfold move
  rw [Signed.inverse_act_act, (rootAction n a).2.1 b, Signed.inverse_act_act, Signed.inverse_act_act]

private theorem lift_weight (ha : L.Relative M a) {u : Weight n →+ Weight n}
    (h : Transport L M a u) (β : Weight n) (hβ : β ∈ positiveWeights M) :
    ∃ γ ∈ positiveWeights L ∪ -positiveWeights L, move a γ = β := by
  obtain ⟨hne,hβ⟩ := Finset.mem_erase.mp hβ
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hβ
  let x := a.inverse.act y
  have he : u (restrict L x) = restrict M y := by rw [← h.comm, Signed.act_inverse_act]
  have hn : restrict L x ≠ 0 := by
    intro hz
    exact hne (by rw [← he, hz, map_zero])
  refine ⟨restrict L x, ?_, (transport_move h _).symm.trans he⟩
  have hx : x ∈ positive k n ∪ -positive k n :=
    Coroot.act_mem_union (Signed.valid_inverse ha.1) (Finset.mem_union_left _ hy)
  rcases Finset.mem_union.mp hx with hpos | hneg
  · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hn, Finset.mem_image_of_mem _ hpos⟩)
  · refine Finset.mem_union_right _ (Finset.mem_neg'.mpr (Finset.mem_erase.mpr
      ⟨neg_ne_zero.mpr hn, Finset.mem_image.mpr ⟨-x, Finset.mem_neg'.mp hneg, map_neg _ _⟩⟩))

private theorem lift_label (ha : L.Relative M a) (z : Lattice n) (hz : z ∈ labels M) :
    ∃ x ∈ labels L ∪ -labels L, a.act x = z := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
  rw [ClassicalFold.signed]
  have hx := Coroot.act_mem_union (Signed.valid_inverse ha.1) (Finset.mem_union_left _ hy)
  refine ⟨fold L (a.inverse.act y), Finset.mem_image_of_mem _ hx, ?_⟩
  rw [← ClassicalFold.step ha (rootAction n a).2.2.2.2.1.1, Signed.act_inverse_act]

private theorem odd_iff (h : Form L) :
    OddUnitary L ↔ k = .linear ∧ n % 2 = 1 ∧ ¬∀ x, L.galois.act x = x := by
  constructor
  · rintro ⟨hk,hn,hg⟩
    refine ⟨hk,hn,fun he => ?_⟩
    have ht := hg (fun _ => 1) ⟨0, by omega⟩
    rw [he] at ht
    norm_num at ht
  · rintro ⟨hk,hn,hg⟩
    rcases h with h | h | h
    · exact (hg h).elim
    · simp [hk] at h
    · exact ⟨hk,hn,h.2⟩

private theorem odd_transport (ha : L.Relative M a) (hf : Form L) (hg : Form M) :
    OddUnitary L ↔ OddUnitary M := by
  rw [odd_iff hf, odd_iff hg]
  have he : (∀ x, L.galois.act x = x) ↔ ∀ x, M.galois.act x = x := by
    constructor
    · intro h x
      obtain ⟨y,rfl⟩ := (rootAction n a).2.2.2.2.1.2 x
      rw [← ha.2.1, h]
    · intro h x
      apply (rootAction n a).2.2.2.2.1.1
      rw [ha.2.1, h]
  rw [he]

private theorem positive_test (hL : L.Standard) (x : Lattice n) (hx : L.galois.act x = x) :
    (if x ∈ labels L then x else -x) ∈ positive k n ↔ x ∈ positive k n ∪ -positive k n := by
  by_cases hs : x ∈ positive k n ∪ -positive k n
  · have hm := ClassicalFold.mem_labels hL x hs
    rw [show fold L x = x by simp [fold, hx]] at hm
    rw [if_congr hm rfl rfl, iff_true_intro hs, iff_true]
    split
    · assumption
    · exact Finset.mem_neg'.mp ((Finset.mem_union.mp hs).resolve_left (by assumption))
  · simp only [Finset.mem_union, Finset.mem_neg', not_or] at hs
    split <;> simp only [Finset.mem_union, Finset.mem_neg', hs.1, hs.2, or_self]

theorem shape_transport (ha : L.Relative M a) (hL : L.Standard) (hM : M.Standard)
    (hf : Form L) (hg : Form M) (z : Lattice n) (hz : z ∈ labels M) :
    shape L (a.inverse.act z) = shape M z := by
  have hm := (classicalOrbitFibre k n M hM hg z hz).1
  have hl : L.galois.act (a.inverse.act z) = a.inverse.act z := by
    apply (rootAction n a).2.2.2.2.1.1
    rw [ha.2.1, Signed.act_inverse_act, hm]
  have hs : a.inverse.act z ∈ positive k n ∪ -positive k n ↔ z ∈ positive k n ∪ -positive k n := by
    refine ⟨fun h => ?_, Coroot.act_mem_union (Signed.valid_inverse ha.1)⟩
    simpa only [Signed.act_inverse_act] using Coroot.act_mem_union ha.1 h
  simp only [shape, positive_test hL _ hl, positive_test hM _ hm, hs, odd_transport ha hf hg]

end RelativeInversions

open RelativeInversions

theorem relativeInversions : RelativeInversionsStatement.{d} := by
  intro k n L M N a b ha D _ B x c A hP hR ε lam
  have hw := reindex B.dual (positiveWeights L) (positiveWeights M) (positiveWeights N)
    (move a) (move b) (move (b.comp a)) (move a.inverse) ε hP.first hP.middle hP.last
    (transport_move hP.step₁) (transport_move hP.step₂) (move_comp a b)
    (fun β => by funext y; simp only [move, Signed.act_inverse_act]) (lift_weight ha hP.step₁)
  have hr := reindex B.reduced (labels L) (labels M) (labels N)
    a.act b.act (b.comp a).act a.inverse.act lam hR.rel₁ hR.rel₂ hR.rel₃
    (fun z => by rw [hR.step₁]) (fun z => by rw [hR.step₂])
    (fun z => ((rootAction n a).2.1 b z).symm) (Signed.inverse_act_act a) (lift_label ha)
  exact ⟨congrArg₂ (· * ·) (congrArg Inv.inv hr.1) hw.1,
    congrArg₂ (· * ·) (congrArg Inv.inv hr.2.1) hw.2.1,
    congrArg₂ (· * ·) (congrArg Inv.inv hr.2.2) hw.2.2, shape_transport ha⟩

end Langlands.Endoscopy.GenericIntertwining
