import Langlands.Endoscopy.CoTempered.InitialReduction
import Langlands.Endoscopy.CoTempered.InitialAscentProof
import Langlands.Endoscopy.CoTempered.InitialSegmentsProof

/-! # Derivatives for a list of Weil classes in the initial case -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open scoped Classical

universe u v a
namespace Reduction

variable {W : Type u} {U : Type a} {S : DerivativeSystem.{u,v} W} {j : S.Rep ↪ U}
  {D : W → ℕ → Module.End ℕ (U →₀ ℕ)} {σ τ : S.Rep} {b : W} {φ : Multiset (W × ℕ)}

private theorem odd_reduced (hS : S.Criterion) (hr : InitialReduced S σ)
    (h : (b,1) ∈ S.param τ) {k : ℕ}
    (hp : S.param τ + Multiset.replicate k (b,1) = S.param σ)
    (hg : ∀ c d, (c,d) ∈ S.param τ → S.gen τ c d = S.gen σ c d) :
    InitialReduced S τ := by
  have hm (x : W × ℕ) : x ∈ S.param τ ↔ x ∈ S.param σ := by
    rw [← hp, Multiset.mem_add, Multiset.mem_replicate]
    exact ⟨Or.inl, fun hh => hh.elim id fun hx => hx.2.symm ▸ h⟩
  intro c d hd hcd
  have hm' := (hm _).mp hcd
  obtain ⟨hl,hz⟩ := hr _ _ hd hm'
  refine ⟨?_,(hS.deriv_eq_none_iff _ _ _ hd hcd).mpr ?_⟩
  · rw [← hp, Multiset.count_add] at hl
    omega
  rcases (hS.deriv_eq_none_iff _ _ _ hd hm').mp hz with ⟨hd',hp',hn⟩ | ⟨rfl,hn⟩
  · have hh := (hm _).mpr hp'
    exact .inl ⟨hd',hh,by rw [hg _ _ hcd, hg _ _ hh]; exact hn⟩
  exact .inr ⟨rfl,by rw [hg _ _ hcd,hn]⟩

private theorem process_one (hS : S.Criterion)
    (hD : ∀ σ σ' b d, 3 ≤ d → (S.param σ).count (b,d) = 1 → S.deriv b d σ = some σ' →
      D b d (Finsupp.single (j σ) 1) = Finsupp.single (j σ') 1)
    (hzero : InitialZero S j (D b 1) b)
    (hr : InitialReduced S σ) (hb : (b,1) ∈ φ)
    (ho : ∀ c d, (c,1) ∈ φ → (c,d) ∈ φ → Odd d)
    (hc : ∀ d, (S.param σ).count (b,d) = φ.count (b,d)) :
    ∃ τ m, 0 < m ∧
      ascentJacquet D b (φ.count (b,1)/2) (initialHeight φ b) (Finsupp.single (j σ) 1) =
        Finsupp.single (j τ) m ∧
      S.param τ + initialLoss φ b = S.param σ ∧
      (∀ c d, (c,d) ∈ S.param τ → S.gen τ c d =
        if c = b ∧ b ∈ initialEven φ then -S.gen σ c d else S.gen σ c d) ∧
      (S.param τ).count (b,1) ≤ 1 ∧ InitialReduced S τ := by
  let k := φ.count (b,1) / 2
  have hmemb (d) : (b,d) ∈ S.param σ ↔ (b,d) ∈ φ := by
    rw [← Multiset.count_pos, ← Multiset.count_pos, hc]
  have hu := hzero σ hr ((hmemb _).mpr hb) (fun d hd => ho b d hb ((hmemb d).mp hd))
  rw [hc 1] at hu
  obtain ⟨r,m,hp',hg,hpos,hJ,_⟩ := hu
  by_cases he : b ∈ initialEven φ
  · obtain ⟨ht,hmax⟩ := initialY_top ho he
    obtain ⟨n,hn⟩ := (mem_initialEven.mp he).2
    have hc' : (S.param σ).count (b,1) = 2*k := by rw [hc]; unfold k; omega
    have hk : 0 < k := by
      have := Multiset.count_pos.mpr hb
      unfold k
      omega
    obtain ⟨τ,hQ,hτ,hgτ,hτr⟩ := initialAscent S j D hS hD σ r b k (initialY φ b) _
      hk hpos hc' ((hmemb _).mpr ht) (fun d hd =>
        ⟨ho _ _ hb ((hmemb d).mp hd),hmax d ((hmemb d).mp hd)⟩) hr hJ hp' hg
    refine ⟨τ,_,hpos,?_,?_,?_,?_,hτr⟩
    · simpa only [initialHeight, ite_eq_left he] using hQ
    · simpa only [initialLoss, ite_eq_left he, ← add_assoc] using hτ
    · simpa only [he, and_true] using hgτ
    · have hh := congrArg (Multiset.count (b,1)) hτ
      simp only [Multiset.count_add, Multiset.count_replicate_self] at hh
      omega
  have hn : ¬Even (φ.count (b,1)) := fun h => he (mem_initialEven.mpr ⟨hb,h⟩)
  have hc' : (S.param r).count (b,1) = 1 := by
    obtain ⟨n,h⟩ := Nat.not_even_iff_odd.mp hn
    have hh := congrArg (Multiset.count (b,1)) hp'
    simp only [Multiset.count_add, Multiset.count_replicate_self, hc] at hh
    omega
  refine ⟨r,_,hpos,?_,?_,?_,hc'.le,odd_reduced hS hr
    (Multiset.count_pos.mp (hc'.trans_gt (by decide))) hp' hg⟩
  · simpa only [initialHeight, ite_eq_right he, ascentJacquet] using hJ
  · simpa only [initialLoss, ite_eq_right he] using hp'
  · simpa only [he, and_false, ite_false] using hg

private theorem outside (φ : Multiset (W × ℕ)) (l : List W) (hb : b ∉ l) (d : ℕ) :
    (∑ c ∈ l.toFinset, initialLoss φ c).count (b,d) = 0 := by
  apply Multiset.count_eq_zero.mpr
  intro h
  obtain ⟨c,hc,hmem⟩ := Multiset.mem_sum.mp h
  have hne : c ≠ b := fun he => hb (he ▸ List.mem_toFinset.mp hc)
  by_cases he : c ∈ initialEven φ <;>
    simp [initialLoss, he, Multiset.mem_replicate, Ne.symm hne] at hmem

end Reduction

open Reduction in
/-- The tempered derivative reduction for any list of distinct classes
occurring at length one. -/
theorem initialReduction : InitialReductionStatement.{u,v,a} := by
  intro W U S j D hS hD σ l hl hm hu ho hr
  induction l with
  | nil =>
    exact ⟨σ,1,one_pos,rfl,by simp,by simp,by simp,hr⟩
  | cons b l ih =>
    obtain ⟨hb,hn⟩ := List.nodup_cons.mp hl
    obtain ⟨τ,m,hpos,hJ,hp,hg,h1,hτ⟩ := ih hn
      (fun c hc => hm c (List.mem_cons_of_mem b hc))
      (fun c hc => hu c (List.mem_cons_of_mem b hc))
    have hc (d) : (S.param τ).count (b,d) = (S.param σ).count (b,d) := by
      conv => rhs; rw [← hp, Multiset.count_add, outside _ _ hb, add_zero]
    obtain ⟨r,n,hpos',hK,hq,hh,h2,hr'⟩ := process_one hS hD (hu b (by simp))
      hτ (hm b (by simp)) ho hc
    refine ⟨r,m*n,Nat.mul_pos hpos hpos',?_,?_,?_,?_,hr'⟩
    · rw [initialProcess, Module.End.mul_apply, hJ,
        show Finsupp.single (j τ) m = m • Finsupp.single (j τ) (1 : ℕ) by
          simp [Finsupp.smul_single], map_smul, hK, Finsupp.smul_single, smul_eq_mul]
    · rw [List.toFinset_cons, Finset.sum_insert (by simpa using hb), ← add_assoc, hq, hp]
    · intro c d hd
      have hd' : (c,d) ∈ S.param τ := by
        rw [← hq]
        exact Multiset.mem_add.mpr (.inl hd)
      rw [hh _ _ hd, hg _ _ hd']
      by_cases he : c = b
      · subst c
        simp [hb]
      simp [he]
    · intro c hc'
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact h2
      have := h1 c hc'
      rw [← hq, Multiset.count_add] at this
      omega

end Langlands.Endoscopy.CoTempered
