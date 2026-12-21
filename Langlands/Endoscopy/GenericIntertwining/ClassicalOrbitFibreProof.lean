import Langlands.Endoscopy.GenericIntertwining.ClassicalOrbitFibre

/-! # Classification of the positive fibres of the orbit sum -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits
open scoped Classical

namespace ClassicalFold

variable {k : Kind} {n : ℕ} {L : Levi k n}

private theorem involutive (h : Form L) : Function.Involutive L.galois.act := by
  intro x
  rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
  · rw [h, h]
  · funext i; rw [h, h]; split <;> simp
  · funext i; rw [h, h, Fin.rev_rev, neg_neg]

private theorem pos_linear {α : Lattice n} (h : α ∈ positive .linear n) :
    ∃ i j : Fin n, i < j ∧ α = axis i - axis j := by
  obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.mp h
  exact ⟨i, j, (Finset.mem_filter.mp hp).2, rfl⟩

private theorem pos_even {α : Lattice n} (h : α ∈ positive .even n) :
    ∃ i j : Fin n, i < j ∧ (α = axis i - axis j ∨ α = axis i + axis j) := by
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨i, j, hij, rfl⟩ := pos_linear h
    exact ⟨i, j, hij, Or.inl rfl⟩
  · obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.mp h
    exact ⟨i, j, (Finset.mem_filter.mp hp).2, Or.inr rfl⟩

private theorem axis_inj {i j : Fin n} (h : axis i = axis j) : i = j := by
  by_contra hn
  have := congrFun h i
  simp [axis, hn] at this

private theorem rev_val (i : Fin n) : i.rev.val = n - (i.val + 1) := rfl

private theorem rev_action (h : ∀ x (i : Fin n), L.galois.act x i = -x i.rev)
    (i j : Fin n) : L.galois.act (axis i - axis j) = axis j.rev - axis i.rev := by
  funext t
  rw [h]
  have he (u : Fin n) : t.rev = u ↔ t = u.rev := by
    rw [← Fin.rev_injective.eq_iff (a := t) (b := u.rev), Fin.rev_rev]
  simp [axis, Pi.single_apply, he, sub_eq_add_neg]

private def projected (i : Fin n) := axis i - axis i.rev

private theorem projected_inj : Function.Injective (projected (n := n)) := by
  intro i j he
  by_contra hn
  have hi := congrFun he i
  have hj := congrFun he j
  simp only [projected, Pi.sub_apply, axis, Pi.single_apply] at hi hj
  have hri := rev_val i
  have hrj := rev_val j
  split_ifs at hi hj <;> omega

private theorem chord {i j u v : Fin n} (hij : i < j)
    (h : projected i - projected j = projected u - projected v) :
    (i = u ∧ j = v) ∨ (i = v.rev ∧ j = u.rev) := by
  have hrev (i : Fin n) : projected i.rev = -projected i := by
    simp [projected]
  have same_first (hi : i = u) : i = u ∧ j = v := by
    subst u
    exact ⟨rfl, projected_inj (sub_right_injective h)⟩
  have same_last (hj : j = v) : i = u ∧ j = v := by
    subst v
    exact ⟨projected_inj (sub_left_injective h), rfl⟩
  have cross_first (hi : i = v.rev) : i = v.rev ∧ j = u.rev := by
    refine ⟨hi, projected_inj ?_⟩
    rw [hi, hrev] at h
    rw [hrev]
    exact sub_right_injective (b := -projected v) (h.trans (by abel_nf))
  have cross_last (hj : j = u.rev) : i = v.rev ∧ j = u.rev := by
    refine ⟨projected_inj ?_, hj⟩
    rw [hj, hrev] at h
    rw [hrev]
    exact sub_left_injective (b := -projected u) (h.trans (by abel_nf))
  by_cases hi : i = u
  · exact Or.inl (same_first hi)
  by_cases hj : j = v
  · exact Or.inl (same_last hj)
  by_cases hv : i = v.rev
  · exact Or.inr (cross_first hv)
  by_cases hu : j = u.rev
  · exact Or.inr (cross_last hu)
  have hpos (x y s t : Fin n) (hxy : x ≠ y) (hxs : x ≠ s) (hxt : x ≠ t.rev)
      (he : projected x - projected y = projected s - projected t) : x = x.rev := by
    have e := congrFun he x
    simp only [projected, Pi.sub_apply, axis, Pi.single_apply] at e
    split_ifs at e <;> omega
  have h₁ := hpos i j u v hij.ne hi hv h
  have h₂ := hpos j i v u hij.ne' hj hu (by simpa using congrArg Neg.neg h)
  have := rev_val i
  have := rev_val j
  omega

private theorem last_flip (h : ∀ x (i : Fin n), L.galois.act x i =
    if i.val + 1 = n then -x i else x i) (j : Fin n) :
    L.galois.act (axis j) = if j.val + 1 = n then -axis j else axis j := by
  funext i
  rw [h]
  by_cases he : i = j
  · subst i; split <;> rfl
  · split_ifs <;> simp [axis, he]

private theorem moved_even {α : Lattice n}
    (h : ∀ x (i : Fin n), L.galois.act x i = if i.val + 1 = n then -x i else x i)
    (hp : α ∈ positive .even n) (hm : L.galois.act α ≠ α) :
    ∃ i j : Fin n, j.val + 1 = n ∧ α + L.galois.act α = axis i + axis i ∧
      ((α = axis i - axis j ∧ L.galois.act α = axis i + axis j) ∨
       (α = axis i + axis j ∧ L.galois.act α = axis i - axis j)) := by
  obtain ⟨i, j, hij, he⟩ := pos_even hp
  have hi : L.galois.act (axis i) = axis i := by rw [last_flip h, ite_eq_right (by omega)]
  have hj : j.val + 1 = n := by
    by_contra hn
    have hj := (last_flip h j).trans (ite_eq_right hn)
    apply hm
    rcases he with rfl | rfl <;> simp [hi, hj]
  have hj' : L.galois.act (axis j) = -axis j := (last_flip h j).trans (ite_eq_left hj)
  refine ⟨i, j, hj, ?_, ?_⟩
  · rcases he with rfl | rfl <;> simp only [map_add, map_sub, hi, hj'] <;> abel
  · rcases he with rfl | rfl
    · left; simp [hi, hj']
    · right; simp [hi, hj', sub_eq_add_neg]

private theorem projected_sum (h : ∀ x (i : Fin n), L.galois.act x i = -x i.rev)
    (i j : Fin n) : (axis i - axis j) + L.galois.act (axis i - axis j) =
      projected i - projected j := by
  rw [rev_action h, projected, projected]
  abel

private theorem unique_pair (hf : Form L) {α β : Lattice n}
    (hα : α ∈ positive k n) (hβ : β ∈ positive k n)
    (ha : L.galois.act α ≠ α) (hb : L.galois.act β ≠ β)
    (he : α + L.galois.act α = β + L.galois.act β) : α = β ∨ α = L.galois.act β := by
  rcases hf with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact (ha (h α)).elim
  · obtain ⟨i, j, hj, hij, h₁⟩ := moved_even h hα ha
    obtain ⟨u, v, hv, huv, h₂⟩ := moved_even h hβ hb
    have hju : j = v := by omega
    have hiu : i = u := by
      have e := hij.symm.trans (he.trans huv)
      apply axis_inj
      funext l
      have := congrFun e l
      simp only [Pi.add_apply] at this
      omega
    subst u v
    rcases h₁ with ⟨e₁, _⟩ | ⟨e₁, _⟩ <;> rcases h₂ with ⟨e₂, e₃⟩ | ⟨e₂, e₃⟩ <;>
      rw [e₃, e₂, e₁] <;> simp
  · obtain ⟨i, j, hij, rfl⟩ := pos_linear hα
    obtain ⟨u, v, _, rfl⟩ := pos_linear hβ
    rw [projected_sum h, projected_sum h] at he
    rw [rev_action h]
    rcases chord hij he with ⟨rfl, rfl⟩ | ⟨e₁, e₂⟩
    · exact Or.inl rfl
    · exact Or.inr (by rw [e₁, e₂])

private theorem fixed_linear (h : ∀ x (i : Fin n), L.galois.act x i = -x i.rev)
    {z : Lattice n} (hz : z ∈ positive .linear n) (he : L.galois.act z = z) :
    ∃ i : Fin n, i < i.rev ∧ z = projected i := by
  obtain ⟨i, j, hij, rfl⟩ := pos_linear hz
  rw [rev_action h] at he
  have hji : j = i.rev := by
    have := congrFun he j
    simp only [Pi.sub_apply, axis, Pi.single_apply] at this
    split_ifs at this <;> omega
  subst j
  exact ⟨i, hij, rfl⟩

private theorem odd_of_sum {i j u : Fin n} (h : projected i - projected j = projected u) :
    n % 2 = 1 := by
  by_contra hn
  let y : Lattice n := fun i => if i < i.rev then 1 else 0
  have hy (l : Fin n) : dotProduct (axis l) y = y l := by
    simp [axis, dotProduct, Pi.single_apply]
  have hodd (l : Fin n) : dotProduct (projected l) y = 1 ∨ dotProduct (projected l) y = -1 := by
    rw [projected, sub_dotProduct, hy, hy]
    simp only [y, Fin.rev_rev]
    have := rev_val l
    split_ifs <;> omega
  have e := congrArg (fun x => dotProduct x y) h
  rw [sub_dotProduct] at e
  have := hodd i
  have := hodd j
  have := hodd u
  omega

private theorem odd_of_overlap (hf : Form L) {α : Lattice n}
    (hα : α ∈ positive k n) (ha : L.galois.act α ≠ α)
    (hz : α + L.galois.act α ∈ positive k n) : OddUnitary L := by
  have he : L.galois.act (α + L.galois.act α) = α + L.galois.act α := by
    rw [map_add, involutive hf α, add_comm]
  rcases hf with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact (ha (h α)).elim
  · obtain ⟨i, _, _, hs, _⟩ := moved_even h hα ha
    obtain ⟨u, v, huv, h₁ | h₁⟩ := pos_even hz <;>
      have e := congrFun (hs.symm.trans h₁) i <;>
      simp only [Pi.sub_apply, Pi.add_apply, axis, Pi.single_apply] at e <;>
      split_ifs at e <;> omega
  · obtain ⟨i, j, _, rfl⟩ := pos_linear hα
    obtain ⟨u, _, hu⟩ := fixed_linear h hz he
    rw [projected_sum h] at hu
    exact ⟨rfl, odd_of_sum hu, h⟩

private theorem overlap_of_odd (hu : OddUnitary L) {z : Lattice n}
    (hz : z ∈ positive k n) (he : L.galois.act z = z) :
    ∃ α ∈ positive k n, L.galois.act α ≠ α ∧ z = α + L.galois.act α := by
  rcases hu with ⟨rfl, hn, h⟩
  obtain ⟨i, hi, rfl⟩ := fixed_linear h hz he
  let m : Fin n := ⟨n / 2, by omega⟩
  have hm : m.rev = m := by
    apply Fin.ext
    rw [rev_val]
    change n - (n / 2 + 1) = n / 2
    omega
  have him : i < m := by
    change i.val < i.rev.val at hi
    rw [rev_val] at hi
    change i.val < n / 2
    omega
  refine ⟨axis i - axis m, ?_, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨(i,m), Finset.mem_filter.mpr ⟨Finset.mem_univ _, him⟩, rfl⟩
  · rw [rev_action h, hm]
    intro e
    have em := congrFun e m
    have hmi : m ≠ i := him.ne'
    have hmir : m ≠ i.rev := fun e => hmi (by simpa [hm] using congrArg Fin.rev e)
    simp [axis, hmi, hmir] at em
  · rw [projected_sum h, show projected m = 0 by rw [projected, hm, sub_self], sub_zero]

private theorem mem_of_pair (hL : L.Standard) (hf : Form L) {α z : Lattice n}
    (hα : α ∈ positive k n) (ha : L.galois.act α ≠ α)
    (he : z = α + L.galois.act α) (hz : L.galois.act z = z) (β : Lattice n) :
    β ∈ fibre L z ↔ (z ∈ positive k n ∧ β = z) ∨ β = α ∨ β = L.galois.act α := by
  rw [fibre, Finset.mem_filter]
  constructor
  · rintro ⟨hβ, e⟩
    by_cases hb : L.galois.act β = β
    · rw [fold, ite_eq_left hb] at e
      exact .inl ⟨e ▸ hβ, e⟩
    · rw [fold, ite_eq_right hb] at e
      exact .inr (unique_pair hf hβ hα hb ha (e.trans he))
  · rintro (⟨h, rfl⟩ | rfl | rfl)
    · exact ⟨h, by rw [fold, ite_eq_left hz]⟩
    · exact ⟨hα, by rw [fold, ite_eq_right ha, he]⟩
    · have hp : L.galois.act α ∈ positive k n := by
        rw [← hL.2.1]
        exact Finset.mem_image_of_mem _ hα
      refine ⟨hp, ?_⟩
      rw [fold, involutive hf α, ite_eq_right ha.symm, add_comm, ← he]

private theorem classified (hL : L.Standard) (hf : Form L) {z : Lattice n}
    (hl : z ∈ labels L) : Classified L z := by
  obtain ⟨γ, hγ, e⟩ := Finset.mem_image.mp hl
  have hz : L.galois.act z = z := by
    rw [← e, fold]
    split
    · assumption
    · rw [map_add, involutive hf γ, add_comm]
  refine ⟨hz, ?_⟩
  by_cases hp : ∃ α ∈ positive k n, L.galois.act α ≠ α ∧ z = α + L.galois.act α
  · obtain ⟨α, hα, ha, he⟩ := hp
    refine .inr ⟨α, hα, ha, he, ?_⟩
    by_cases h : z ∈ positive k n
    · refine .inr ⟨odd_of_overlap hf hα ha (he ▸ h), h, ?_⟩
      ext β
      simp only [mem_of_pair hL hf hα ha he hz, h, true_and, Finset.mem_insert,
        Finset.mem_singleton]
    · refine .inl ⟨h, ?_⟩
      ext β
      simp only [mem_of_pair hL hf hα ha he hz, h, false_and, false_or, Finset.mem_insert,
        Finset.mem_singleton]
  · have eq {β : Lattice n} (hβ : β ∈ positive k n) (eβ : fold L β = z) : β = z := by
      by_cases hb : L.galois.act β = β
      · rwa [fold, ite_eq_left hb] at eβ
      · rw [fold, ite_eq_right hb] at eβ
        exact (hp ⟨β, hβ, hb, eβ.symm⟩).elim
    have h : z ∈ positive k n := eq hγ e ▸ hγ
    refine .inl ⟨fun hu => hp (overlap_of_odd hu h hz), h, ?_⟩
    ext β
    rw [fibre, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hb, eb⟩ => eq hb eb, by rintro rfl; exact ⟨h, by rw [fold, ite_eq_left hz]⟩⟩

end ClassicalFold

theorem classicalOrbitFibre : ClassicalOrbitFibreStatement := by
  intro k n L hL hf z hz
  exact ClassicalFold.classified hL hf hz

end Langlands.Endoscopy.GenericIntertwining
