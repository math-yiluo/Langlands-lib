import Langlands.Endoscopy.GenericIntertwining.ClassicalFold
import Langlands.Endoscopy.Classical.TitsRootActionProof
import Langlands.Endoscopy.Classical.TitsCentralLatticeProof

/-! # Transport and complete returning fibres for orbit sums -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits LiftScalar
open scoped Classical Pointwise

namespace ClassicalFold

variable {k : Kind} {n : ℕ} {L M N : Levi k n} {a b : Signed n}

private def height (v : Lattice n) : ℤ := dotProduct v (fun i => (n : ℤ) - i.val)

private theorem height_add (x y : Lattice n) : height (x + y) = height x + height y :=
  add_dotProduct _ _ _

theorem fold_neg (L : Levi k n) (x : Lattice n) : fold L (-x) = -fold L x := by
  simp only [fold, map_neg, neg_inj]
  split <;> simp [add_comm]

theorem step (ha : L.Relative M a) (hinj : Function.Injective a.act) (x : Lattice n) :
    fold M (a.act x) = a.act (fold L x) := by
  simp only [fold, ← ha.2.1 x, hinj.eq_iff]
  split <;> simp

theorem disjoint (hL : L.Standard) : Disjoint (labels L) (-labels L) := by
  have pos {z} (hz : z ∈ labels L) : 0 < height z := by
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hz
    unfold fold
    split
    · exact Coroot.height_pos hα
    · rw [height_add]
      apply add_pos (Coroot.height_pos hα)
      apply Coroot.height_pos (k := k)
      rw [← hL.2.1]
      exact Finset.mem_image_of_mem _ hα
  apply Finset.disjoint_left.mpr
  intro z hz hn
  obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.mp hn
  have h : height (-y) = -height y := neg_dotProduct _ _
  have := pos hz
  have := pos hy
  omega

theorem mem_labels (hL : L.Standard) (x : Lattice n)
    (hx : x ∈ positive k n ∪ -positive k n) : fold L x ∈ labels L ↔ x ∈ positive k n := by
  refine ⟨fun hf => ?_, fun h => Finset.mem_image_of_mem _ h⟩
  rcases Finset.mem_union.mp hx with h | h
  · exact h
  obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.mp h
  exact False.elim (Finset.disjoint_left.mp (disjoint hL) hf
    (Finset.mem_neg.mpr ⟨fold L y, Finset.mem_image_of_mem _ hy, (fold_neg _ _).symm⟩))

theorem signed (L : Levi k n) :
    labels L ∪ -labels L = (positive k n ∪ -positive k n).image (fold L) := by
  rw [Finset.image_union]
  unfold labels
  congr 1
  ext x
  simp only [Finset.mem_neg, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨-y, ⟨y, hy, rfl⟩, fold_neg _ _⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨fold L y, ⟨y, hy, rfl⟩, (fold_neg _ _).symm⟩

private theorem maps (ha : L.Relative M a) (hi : Function.Injective a.act)
    (hm : ∀ r ∈ positive k n ∪ -positive k n, a.act r ∈ positive k n ∪ -positive k n) :
    ∀ z ∈ labels L ∪ -labels L, a.act z ∈ labels M ∪ -labels M := by
  rw [signed, signed]
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image.mpr ⟨a.act x, hm x hx, step ha hi x⟩

private theorem signed_neg {p : Finset (Lattice n)} {x : Lattice n} (hx : x ∈ p ∪ -p) :
    -x ∈ p ∪ -p := by
  rcases Finset.mem_union.mp hx with h | h
  · exact Finset.mem_union_right _ (Finset.mem_neg.mpr ⟨x, h, rfl⟩)
  obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.mp h
  rw [neg_neg]
  exact Finset.mem_union_left _ hy

private theorem filter_image {S : Finset (Lattice n)} {f : Lattice n → Lattice n}
    {p q : Lattice n → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ α ∈ S, p (f α) ↔ q α) : (S.image f).filter p = (S.filter q).image f := by
  ext z
  constructor
  · intro hz
    obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hz
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, (h α hα).mp hp⟩, rfl⟩
  · intro hz
    obtain ⟨α, hm, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hα, hq⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hα, (h α hα).mpr hq⟩

private theorem mem_filter_image {S : Finset (Lattice n)} {f : Lattice n → Lattice n}
    {p q : Lattice n → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ α ∈ S, p (f α) ↔ q α) (α : Lattice n) (hα : α ∈ S) :
    f α ∈ (S.image f).filter p ↔ α ∈ S.filter q := by
  rw [Finset.mem_filter, Finset.mem_filter]
  exact and_congr (iff_of_true (Finset.mem_image_of_mem f hα) hα) (h α hα)

theorem realize (hL : L.Standard) (hM : M.Standard) (hN : N.Standard)
    (ha : L.Relative M a) (hb : M.Relative N b)
    (hi : Function.Injective a.act) (hj : Function.Injective b.act)
    (hp : Disjoint (positive k n) (-positive k n))
    (hma : ∀ r ∈ positive k n ∪ -positive k n, a.act r ∈ positive k n ∪ -positive k n)
    (hmb : ∀ r ∈ positive k n ∪ -positive k n, b.act r ∈ positive k n ∪ -positive k n) :
    ∃ A R : Path (Lattice n), Realizes L M N a b A R := by
  let p := positive k n
  let A : Path (Lattice n) := ⟨p, p, p, hp, hp, hp, a.act, b.act, hma, hmb⟩
  let R : Path (Lattice n) := ⟨labels L, labels M, labels N, disjoint hL, disjoint hM,
    disjoint hN, a.act, b.act, maps ha hi hma, maps hb hj hmb⟩
  have h₁ (α) (h : α ∈ p ∪ -p) : fold L α ∈ labels L ↔ α ∈ p := mem_labels hL α h
  have h₂ (α) (h : α ∈ p ∪ -p) : a.act (fold L α) ∈ labels M ↔ a.act α ∈ p := by
    rw [← step ha hi]; exact mem_labels hM _ (hma α h)
  have hn₂ (α) (h : α ∈ p ∪ -p) : -a.act (fold L α) ∈ labels M ↔ -a.act α ∈ p := by
    rw [← step ha hi, ← fold_neg]; exact mem_labels hM _ (signed_neg (hma α h))
  have h₃ (α) (h : α ∈ p ∪ -p) : b.act (a.act (fold L α)) ∈ labels N ↔ b.act (a.act α) ∈ p := by
    rw [← step ha hi, ← step hb hj]; exact mem_labels hN _ (hmb _ (hma α h))
  have hn₃ (α) (h : α ∈ p ∪ -p) : -b.act (a.act (fold L α)) ∈ labels N ↔ -b.act (a.act α) ∈ p := by
    rw [← step ha hi, ← step hb hj, ← fold_neg]; exact mem_labels hN _ (signed_neg (hmb _ (hma α h)))
  have hret : A.returning = returning k a b := by
    ext α
    change α ∈ (p ∪ -p).filter (fun r => r ∈ p ∧ -a.act r ∈ p ∧ b.act (a.act r) ∈ p) ↔
      α ∈ p.filter (fun r => -a.act r ∈ p ∧ b.act (a.act r) ∈ p)
    rw [Finset.mem_filter, Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨Finset.mem_union_left _ h.1, h⟩⟩
  refine ⟨A, R, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [A, R, Path.first]
    rw [signed]
    exact filter_image fun α h => and_congr (h₁ α h) (hn₂ α h)
  · dsimp only [A, R, Path.second]
    rw [signed]
    exact filter_image fun α h => and_congr (h₂ α h) (hn₃ α h)
  · dsimp only [A, R, Path.direct]
    rw [signed]
    exact filter_image fun α h => and_congr (h₁ α h) (hn₃ α h)
  · rw [← hret]
    dsimp only [A, R, Path.returning]
    rw [signed]
    exact filter_image fun α h => and_congr (h₁ α h) (and_congr (hn₂ α h) (h₃ α h))
  · intro z hz
    ext α
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨fun h => ⟨(Finset.mem_filter.mp h.1).1, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    rw [← hret]
    rw [← h.2] at hz
    dsimp only [A, R, Path.returning] at hz ⊢
    rw [signed] at hz
    exact (mem_filter_image (fun x hx => and_congr (h₁ x hx) (and_congr (hn₂ x hx) (h₃ x hx)))
      α (Finset.mem_union_left _ h.1)).mp hz

end ClassicalFold

theorem classicalFold_of_rootAction (hr : RootActionStatement) : ClassicalFoldStatement := by
  intro k n L M N hL hM hN a b ha hb
  have signed (g : Signed n) := (hr n g).2.2.2.2.2.2 k
  exact ClassicalFold.realize hL hM hN ha hb (hr n a).2.2.2.2.1.1 (hr n b).2.2.2.2.1.1
    (signed a).1 (((signed a).2 ha.1).2.2) (((signed b).2 hb.1).2.2)

theorem classicalFold : ClassicalFoldStatement :=
  classicalFold_of_rootAction rootAction

end Langlands.Endoscopy.GenericIntertwining
