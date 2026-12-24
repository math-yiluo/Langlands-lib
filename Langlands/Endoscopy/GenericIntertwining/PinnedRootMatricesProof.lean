import Langlands.Endoscopy.GenericIntertwining.PinnedRootMatrices

/-! # Computing the pinned action in matrix coordinates -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned ClassicalFold
open scoped Classical

universe u v

namespace PinnedRoot

variable {n : ℕ} {k : Kind} {L : Levi k n} {β : Weight n}
  {G : Type u} [Group G] [TopologicalSpace G] {η : G →ₜ* ℂˣ}
  {V : FiniteRepresentation.{0,u,v} ℂ G}

private theorem invariant (w : Signed n) (x y : Lattice n) :
    dotProduct (w.act x) (w.act y) = dotProduct x y := by
  refine Eq.trans ?_ (Equiv.sum_comp w.perm.symm fun i => x i * y i)
  apply Finset.sum_congr rfl
  intro i _
  simp only [Signed.act, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  split <;> simp

private def onLines (hL : L.Standard) (a : ↥(lines L β)) : ↥(lines L β) := by
  refine ⟨L.galois.act a.val, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · rw [← hL.2.1]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp a.property).1
  · refine Eq.trans ?_ (Finset.mem_filter.mp a.property).2
    funext x
    change (if x ∈ L.splitCenter then dotProduct (L.galois.act a.val) x else 0) =
      if x ∈ L.splitCenter then dotProduct a.val x else 0
    split
    · rename_i hx
      simpa only [show L.galois.act x = x from hx.1] using invariant L.galois a.val x
    · rfl

private theorem from_coefficients (hL : L.Standard) (hf : Form L) (hη : η ^ 2 = 1)
    (B : Module.Basis ↥(lines L β) ℂ V)
    (h : ∀ a : ↥(lines L β), ∃ c : ℂ,
      (onLines hL a = a → c = if OddUnitary L then -1 else 1) ∧
      ∀ g, V.representation g (B a) = if η g = 1 then B a else c • B (onLines hL a)) :
    RootBasis L η β V := by
  choose c hc ha using h
  by_cases ht : ∀ g, η g = 1
  · refine ⟨onLines hL, B, fun _ => if OddUnitary L then -1 else 1,
      fun _ => rfl, fun _ => ?_, fun _ _ => rfl, fun g a => ?_⟩
    · split <;> simp
    · simp only [ha, ht, ite_true]
  push Not at ht
  obtain ⟨g, hg⟩ := ht
  have hg₂ : η (g * g) = 1 := by
    simpa [pow_two] using congrArg (fun f : G →ₜ* ℂˣ => f g) hη
  refine ⟨onLines hL, B, c, fun _ => rfl, ?_, hc, fun g a => ha a g⟩
  intro a
  have hi : onLines hL (onLines hL a) = a := by
    apply Subtype.ext
    change L.galois.act (L.galois.act a.val) = a.val
    rcases hf with h | ⟨_, h⟩ | ⟨_, h⟩
    · rw [h, h]
    · funext i
      rw [h, h]
      split <;> simp
    · funext i
      rw [h, h, Fin.rev_rev, neg_neg]
  have he := ha a (g * g)
  rw [ite_eq_left hg₂, map_mul, Module.End.mul_apply, ha, ite_eq_right hg, map_smul,
    ha, ite_eq_right hg, hi, smul_smul] at he
  exact (smul_left_injective ℂ (B.ne_zero a)) (he.trans (one_smul ℂ (B a)).symm)

private theorem unitary_single (i j : Fin n) :
    unitary (Matrix.single i j 1) =
      (- (-1 : ℂ) ^ (j.rev.val + i.rev.val)) • Matrix.single j.rev i.rev 1 := by
  ext r s
  have he (t u : Fin n) : t.rev = u ↔ t = u.rev := by
    rw [← Fin.rev_injective.eq_iff (a := t) (b := u.rev), Fin.rev_rev]
  simp only [unitary, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, he]
  split_ifs <;> simp_all

private theorem reversal (h : ∀ x (i : Fin n), L.galois.act x i = -x i.rev)
    (i j : Fin n) : L.galois.act (axis i - axis j) = axis j.rev - axis i.rev := by
  funext t
  rw [h]
  have he (u : Fin n) : t.rev = u ↔ t = u.rev := by
    rw [← Fin.rev_injective.eq_iff (a := t) (b := u.rev), Fin.rev_rev]
  simp [axis, Pi.single_apply, he, sub_eq_add_neg]

private theorem unitary_basis (hL : L.Standard) (hη : η ^ 2 = 1)
    (hm : UnitaryModel L η β V) : RootBasis L η β V := by
  obtain ⟨rfl, h, B, read, hinj, hb, ha⟩ := hm
  apply from_coefficients hL (.inr (.inr ⟨rfl, h⟩)) hη B
  intro a
  have hp : a.val ∈ positive .linear n := (Finset.mem_filter.mp a.property).1
  obtain ⟨⟨i, j⟩, hp, he⟩ := Finset.mem_image.mp hp
  have hij : i < j := (Finset.mem_filter.mp hp).2
  have ea : a.val = axis i - axis j := he.symm
  have eb : (onLines hL a).val = axis j.rev - axis i.rev := by
    change L.galois.act a.val = _
    rw [ea, reversal h]
  refine ⟨- (-1 : ℂ) ^ (j.rev.val + i.rev.val), ?_, ?_⟩
  · intro hf
    rw [hf, ea] at eb
    have hji : j = i.rev := by
      have := congrFun eb j
      simp only [Pi.sub_apply, axis, Pi.single_apply] at this
      split_ifs at this <;> omega
    have eodd : OddUnitary L ↔ n % 2 = 1 := ⟨fun h => h.2.1, fun hn => ⟨rfl, hn, h⟩⟩
    rw [hji, Fin.rev_rev, if_congr eodd rfl rfl]
    have hr : i.rev.val = n - (i.val + 1) := rfl
    split
    · rw [show i.val + i.rev.val = 2 * (n / 2) by omega, pow_mul]
      norm_num
    · rw [show i.val + i.rev.val = 2 * ((n - 1) / 2) + 1 by omega, pow_succ, pow_mul]
      norm_num
  · intro g
    apply hinj
    rw [ha]
    split
    · rfl
    · rw [map_smul, hb a i j hij ea, hb _ j.rev i.rev (Fin.rev_lt_rev.mpr hij) eb,
        unitary_single]

private theorem swap_swap (a : Bool × Fin n) : swap (swap a) = a := by
  rcases a with ⟨b,i⟩
  by_cases h : i.val + 1 = n <;> simp [swap, h]

private theorem orthogonal_single (a b : Bool × Fin n) :
    orthogonal (Matrix.single a b 1) = Matrix.single (swap a) (swap b) 1 := by
  ext r s
  have he (x y : Bool × Fin n) : swap x = y ↔ x = swap y := by
    rw [← (show Function.Involutive (@swap n) from swap_swap).injective.eq_iff
      (a := x) (b := swap y), swap_swap]
  simp [orthogonal, Matrix.single_apply, he]

private theorem orthogonal_vector {i j : Fin n} (hij : i < j) (b : Bool) :
    orthogonal (vector i j b) = vector i j (if j.val + 1 = n then !b else b) := by
  have hi : i.val + 1 ≠ n := by omega
  have hs (X Y : Square n) : orthogonal (X - Y) = orthogonal X - orthogonal Y := rfl
  rw [vector, hs, orthogonal_single, orthogonal_single]
  by_cases hj : j.val + 1 = n <;> simp [swap, hi, hj, vector]

private theorem last_flip (h : ∀ x (i : Fin n), L.galois.act x i =
    if i.val + 1 = n then -x i else x i) (j : Fin n) :
    L.galois.act (axis j) = if j.val + 1 = n then -axis j else axis j := by
  funext i
  rw [h]
  by_cases he : i = j
  · subst i
    split <;> rfl
  · split_ifs <;> simp [axis, he]

private theorem orthogonal_basis (hL : L.Standard) (hη : η ^ 2 = 1)
    (hm : OrthogonalModel L η β V) : RootBasis L η β V := by
  obtain ⟨rfl, h, B, read, hinj, hb, ha⟩ := hm
  apply from_coefficients hL (.inr (.inl ⟨rfl, h⟩)) hη B
  intro a
  have hp : a.val ∈ positive .even n := (Finset.mem_filter.mp a.property).1
  have he : ∃ i j : Fin n, i < j ∧ ∃ b : Bool, a.val = root i j b := by
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨⟨i,j⟩, hp, e⟩ := Finset.mem_image.mp hp
      exact ⟨i, j, (Finset.mem_filter.mp hp).2, false, by
        change a.val = axis i + -axis j
        rw [← sub_eq_add_neg]
        exact e.symm⟩
    · obtain ⟨⟨i,j⟩, hp, e⟩ := Finset.mem_image.mp hp
      exact ⟨i, j, (Finset.mem_filter.mp hp).2, true, e.symm⟩
  obtain ⟨i,j,hij,b,ea⟩ := he
  have hi : i.val + 1 ≠ n := by omega
  have eb : (onLines hL a).val = root i j (if j.val + 1 = n then !b else b) := by
    change L.galois.act a.val = _
    rw [ea]
    cases b <;> by_cases hj : j.val + 1 = n <;> simp [root, last_flip h, hi, hj]
  refine ⟨1, fun _ => by simp [OddUnitary], ?_⟩
  intro g
  apply hinj
  rw [ha]
  split
  · rfl
  · rw [one_smul, hb a i j hij b ea, hb _ i j hij _ eb, orthogonal_vector hij]

private theorem split_basis (hm : SplitModel L β V) : RootBasis L η β V := by
  obtain ⟨hs, ha, ⟨B⟩⟩ := hm
  have hu : ¬ OddUnitary L := by
    rintro ⟨_,hn,hg⟩
    let i : Fin n := ⟨0, by omega⟩
    have hh := hg (fun _ => 1) i
    rw [hs] at hh
    norm_num at hh
  exact ⟨id, B, fun _ => 1, fun a => (hs a.val).symm, fun _ => one_mul _,
    fun _ _ => by simp [hu], fun g a => by simp [ha]⟩

end PinnedRoot

open PinnedRoot

theorem pinnedRootMatrices : PinnedRootMatricesStatement.{u,v} := by
  intro G _ _ η hη k n L hL β V hm
  rcases hm with h | h | h
  · exact split_basis h
  · exact unitary_basis hL hη h
  · exact orthogonal_basis hL hη h

end Langlands.Endoscopy.GenericIntertwining
