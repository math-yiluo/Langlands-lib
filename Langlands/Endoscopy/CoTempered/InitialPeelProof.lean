import Langlands.Endoscopy.CoTempered.InitialPeel

/-! # Removing the additional singleton pairs by paired Jacquet operators -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Finsupp
open scoped Classical

universe u v a
namespace Peel
variable {W : Type u} {T : Type v} {U : Type a}
    {D' : W → ℕ → Module.End ℕ (U →₀ ℕ)} {res : U → T} {seg : U → Multiset (W × ℤ × ℕ)}
    {emb : U → List (W × ℤ × ℕ) → T → Prop} {b : W} {k : ℕ} {q : U}
    (E : InitialOpposite D' res seg emb)

private theorem monotone (F : Module.End ℕ (U →₀ ℕ)) {x y : U →₀ ℕ} (h : x ≤ y) : F x ≤ F y := by
  obtain ⟨z,rfl⟩ := exists_add_of_le h
  rw [map_add]
  exact le_self_add

private theorem extra {s : W × ℤ × ℕ} (h : s ∈ initialExtra b k) :
    ∃ i, 0 < i ∧ i ≤ k ∧ s = initialPoint b i := by
  induction k with
  | zero => simp [initialExtra] at h
  | succ k ih =>
    rw [initialExtra, Multiset.mem_cons, Multiset.mem_cons] at h
    rcases h with h | h | h
    · exact ⟨_,Nat.succ_pos k, le_rfl,h⟩
    · exact ⟨_,Nat.succ_pos k, le_rfl,h⟩
    obtain ⟨i,hi,hk,rfl⟩ := ih h
    exact ⟨i,hi,by omega,rfl⟩

include E in
private theorem pull (hk : 0 < k) (t : T) (l L : List (W × ℤ × ℕ))
    (hs : l.Pairwise (fun s x => x.2.1 ≤ s.2.1)) (hm : initialPoint b k ∈ l)
    (hh : ∀ s ∈ l, s ≠ initialPoint b k → 2*(k : ℤ) ≤ s.2.1 →
       ∃ (c : W) (y : ℕ), s = (c, (y : ℤ), y+1))
    (he : emb q (L ++ l) t) : emb q (L ++ initialPoint b k :: l.erase (initialPoint b k)) t := by
  induction l generalizing L with
  | nil => simp at hm
  | cons s l ih =>
    by_cases h : s = initialPoint b k
    · subst s; simpa using he
    have hm' := (List.mem_cons.mp hm).resolve_left (Ne.symm h)
    obtain ⟨hs',ho⟩ := List.pairwise_cons.mp hs
    have hle : 2*(k : ℤ) ≤ s.2.1 := hs' _ hm'
    obtain ⟨c,y,rfl⟩ := hh s (by simp) h hle
    have hx := ih (L ++ [(c, (y : ℤ), y+1)]) ho hm' (fun x h => hh x (List.mem_cons_of_mem _ h))
      (by simpa using he)
    rw [List.erase_cons_tail (by simp [h])]
    exact E.swap q t L _ b c y k hk (by dsimp at hle; omega) (by simpa using hx)

include E in
private theorem step (hk : 0 < k) (Δ : Multiset (W × ℤ × ℕ))
    (hpos : ∀ s ∈ Δ, 0 < s.2.1)
    (hh : ∀ s ∈ Δ, s ≠ initialPoint b k → 2*(k : ℤ) ≤ s.2.1 →
       ∃ (c : W) (y : ℕ), s = (c, (y : ℤ), y+1))
    (hq : seg q = initialPoint b k ::ₘ Δ) :
    ∃ p, single p 1 ≤ D' b (2*k+1) (single q 1) ∧ seg p = Δ ∧ res p = res q := by
  obtain ⟨l,hl,hs,he⟩ := E.listed q
  rw [hq] at hl
  have hm : initialPoint b k ∈ l := by rw [← Multiset.mem_coe,hl]; simp
  have hh' (s) (h : s ∈ l) (hne : s ≠ initialPoint b k) := hh s (by
    rw [← Multiset.mem_coe,hl,Multiset.mem_cons] at h
    exact h.resolve_left hne) hne
  have hx := pull E hk (res q) l [] hs hm hh' he
  obtain ⟨p,hp,hpe⟩ := E.remove q (res q) _ b k hk hx
  have hΔ : (l.erase (initialPoint b k) : Multiset _) = Δ := by
    rw [← Multiset.coe_erase,hl,Multiset.erase_cons_head]
  have ho := hs.sublist (List.erase_sublist (a := initialPoint b k) (l := l))
  obtain ⟨hseg,hr⟩ := E.standard p _ _ (fun s h => hpos s (by rwa [← hΔ,Multiset.mem_coe])) ho hpe
  exact ⟨p,hp,hseg.trans hΔ,hr⟩

end Peel
open Peel in
/-- The paired Jacquet operator has a constituent with the original
residual representation and with all the additional pairs removed. -/
theorem initialPeel : InitialPeelStatement.{u,v,a} := by
  intro W T U D' res seg emb E Δ b k q hΔ hq
  induction k generalizing q with
  | zero => exact ⟨q,le_rfl,by simpa [initialExtra] using hq,rfl⟩
  | succ k ih =>
    let s := initialPoint b (k+1)
    let r := Δ + initialExtra b k
    have hr (x) (h : x ∈ r) : 0 < x.2.1 ∧
        (2*((k+1 : ℕ) : ℤ) ≤ x.2.1 → ∃ (c : W) (y : ℕ), x = (c, (y : ℤ), y+1)) := by
      rcases Multiset.mem_add.mp h with hx | hx
      · obtain ⟨c,y,hy,rfl⟩ := hΔ x hx
        exact ⟨by dsimp; omega,fun _ => ⟨_,_,rfl⟩⟩
      obtain ⟨i,hi,hk,rfl⟩ := extra hx
      simp only [initialPoint]
      exact ⟨by omega,fun h => by omega⟩
    have hq' : seg q = s ::ₘ s ::ₘ r := by rw [hq,initialExtra,Multiset.add_cons,Multiset.add_cons]
    have hs : 0 < s.2.1 := by unfold s initialPoint; dsimp; omega
    obtain ⟨p,hp,hp',hep⟩ := step E (Nat.succ_pos k) (s ::ₘ r)
      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h.symm ▸ hs) (fun h => (hr x h).1))
      (fun x hx hn => (hr x ((Multiset.mem_cons.mp hx).resolve_left hn)).2) hq'
    obtain ⟨t,ht,ht',het⟩ := step E (Nat.succ_pos k) r (fun x h => (hr x h).1)
      (fun x h _ => (hr x h).2) hp'
    obtain ⟨u,hu,hu',heu⟩ := ih t ht'
    refine ⟨u,hu.trans ?_,hu',heu.trans (het.trans hep)⟩
    rw [pairJacquet,Module.End.mul_apply,pow_two,Module.End.mul_apply]
    exact monotone _ (ht.trans (monotone _ hp))

end Langlands.Endoscopy.CoTempered
