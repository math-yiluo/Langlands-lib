import Langlands.Stabilization.Ordinary.Local.ThreePlaceExponent
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! # A progression of regular points in the three-place comparison -/

namespace Langlands.Stabilization.Ordinary.Local

universe u v

private theorem regularProgression {T : Type u} [AddCommGroup T] [TopologicalSpace T]
    [IsTopologicalAddGroup T] {A : Set T} (ho : IsOpen A) (hd : Dense A)
    (a d : T) (N : ℕ) : ∃ b : T, ∀ k ≤ N, b + k • d ∈ A ∧ a - (b + k • d) ∈ A := by
  let V := A ∩ (fun t => a - t) ⁻¹' A
  have hV : IsOpen V := ho.inter (ho.preimage (continuous_const.sub continuous_id))
  have dV : Dense V := hd.inter_of_isOpen_left (hd.preimage (isOpenMap_sub_left a)) ho
  have aux : ∀ n : ℕ, ∃ W : Set T, IsOpen W ∧ Dense W ∧
      ∀ b ∈ W, ∀ k ≤ n, b + k • d ∈ V := by
    intro n
    induction n with
    | zero =>
      refine ⟨V, hV, dV, ?_⟩
      intro b hb k hk
      simpa [Nat.eq_zero_of_le_zero hk] using hb
    | succ n ih =>
      obtain ⟨W, hW, dW, hmem⟩ := ih
      refine ⟨W ∩ (fun b => b + (n + 1) • d) ⁻¹' V,
        hW.inter (hV.preimage (continuous_id.add continuous_const)),
        dW.inter_of_isOpen_left (dV.preimage (isOpenMap_add_right _)) hW, ?_⟩
      intro b hb k hk
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact hb.2
      · exact hmem b hb.1 k (Nat.le_of_lt_succ hlt)
  obtain ⟨W, _, dW, hmem⟩ := aux N
  obtain ⟨b, hb⟩ := dW.nonempty
  exact ⟨b, hmem b hb⟩

/-- Compare regular triples along a progression and use one period in the closure. -/
theorem threePlaceExponent : ThreePlaceExponentStatement.{u,v} := by
  intro T R _ _ _ _ _ _ S N hN h12 h13 hpow A B hA dA hneg hB hpt e c he hc hodd hsum
  let U : Set (T × T × T × R) := A ×ˢ A ×ˢ A ×ˢ B
  let f : T × T × T × R → ℂ := fun p => e p.1 + e p.2.1 + e p.2.2.1 + c p.2.2.2
  have hU : IsOpen U := hA.prod (hA.prod (hA.prod hB))
  have hf : ContinuousOn f U := by
    refine ((ContinuousOn.add ?_ ?_).add ?_).add ?_
    · exact he.comp continuous_fst.continuousOn (fun _ h => h.1)
    · exact he.comp continuous_snd.fst.continuousOn (fun _ h => h.2.1)
    · exact he.comp continuous_snd.snd.fst.continuousOn (fun _ h => h.2.2.1)
    · exact hc.comp continuous_snd.snd.snd.continuousOn (fun _ h => h.2.2.2)
  have hzero : Set.EqOn f (fun _ => 0) (U ∩ (S : Set _)) := by
    rintro ⟨x, y, z, r⟩ ⟨⟨hx, hy, hz, hr⟩, hs⟩
    exact hsum x hx y hy z hz r hr hs
  have hcl : Set.EqOn f (fun _ => 0) (U ∩ closure (S : Set _)) :=
    hzero.of_subset_closure (hf.mono Set.inter_subset_left) continuousOn_const
      (fun _ h => ⟨h.1, subset_closure h.2⟩) hU.inter_closure
  obtain ⟨⟨u, v, w, r⟩, hp, hr⟩ := hpt
  let a := u + v + w
  have triple (y z : T) : (y, z, a - y - z, r) ∈ S.topologicalClosure := by
    have heq : (y, z, a - y - z, r) = (u, v, w, r) + (v-z, -(v-z), 0, 0) +
        (w-(a-y-z), 0, -(w-(a-y-z)), 0) := by
      ext <;> simp [a]
      abel
    rw [heq]
    exact S.topologicalClosure.add_mem (S.topologicalClosure.add_mem hp (h12 _)) (h13 _)
  have eqn (y z t : T) (hy : y ∈ A) (hz : z ∈ A) (ht : t ∈ A)
      (hm : (y, z, t, r) ∈ S.topologicalClosure) : e y + e z + e t + c r = 0 :=
    hcl (x := (y,z,t,r)) ⟨⟨hy,hz,ht,hr⟩, hm⟩
  intro x hx
  let d := x - -x
  obtain ⟨b, hb⟩ := regularProgression hA dA (a-x) d N
  let p := fun k : ℕ => b + k • d
  have period : e (p N) = e (p 0) := by
    have hmove : (0, N • d, 0, (0:R)) ∈ S.topologicalClosure := by
      have heq : ((0, N • d, 0, 0) : T × T × T × R) =
          ((N • d, 0, 0, 0) : T × T × T × R) -
          ((N • d, -(N • d), 0, 0) : T × T × T × R) := by ext <;> simp
      rw [heq]
      exact S.topologicalClosure.sub_mem (hpow d) (h12 _)
    have moved : (x, p N, a-x-p 0, r) ∈ S.topologicalClosure := by
      simpa [p] using S.topologicalClosure.add_mem (triple x (p 0)) hmove
    obtain ⟨h0, ht⟩ := hb 0 (Nat.zero_le N)
    linear_combination eqn x (p N) _ hx (hb N le_rfl).1 ht moved -
      eqn x (p 0) _ hx h0 ht (triple x (p 0))
  have iter (k : ℕ) (hk : k ≤ N) : e (p k) = e (p 0) + (k : ℂ) * (2 * e x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      obtain ⟨hkA, ht⟩ := hb k hk'
      have hstep : (-x, p (k+1), a-x-p k, r) ∈ S.topologicalClosure := by
        have heq : a-x-p k = a- -x-p (k+1) := by
          simp only [p, succ_nsmul, d]
          abel
        rw [heq]
        exact triple _ _
      rw [Nat.cast_succ]
      linear_combination eqn (-x) (p (k+1)) _ (hneg x hx) (hb _ hk).1 ht hstep -
        eqn x (p k) _ hx hkA ht (triple x (p k)) + ih hk' - hodd x hx
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h : (N : ℂ) * (2 * e x) = 0 := by linear_combination period - iter N le_rfl
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)).resolve_left (by norm_num)

end Langlands.Stabilization.Ordinary.Local
