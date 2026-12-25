import Langlands.Endoscopy.CoTempered.MixedEnlargementFamily

/-! # The mixed string for an enlarged tempered parameter in a fixed family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open MixedReplacement
universe w v g r
namespace MixedEnlargementFamily
variable {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}

/-- Two copies of one block leave the correction of Lemma 7.1.2 unchanged everywhere. -/
private theorem unchanged (φ : Multiset (W × ℕ)) (b c : W) (n e : ℕ) :
    correction (φ + Multiset.replicate 2 (b,n)) c e = correction φ c e := by
  by_cases h : b = c
  · subst b
    simp only [correction, baseCount_add_pair, pow_add, neg_one_sq, mul_one]
  · simp [correction, baseCount, Ne.symm h]

/-- Away from the string, the chain and case (4c) persist for values agreeing on old blocks. -/
private theorem enlarge (C : StarChain φ p) (hc : C.CaseC) (b : W) (n : ℕ)
    (h : b ≠ C.ρ ∨ n < C.d) (q : W → ℕ → ℂ) (hq : ∀ c e, (c,e) ∈ φ → q c e = p c e) :
    ∃ B : StarChain (φ + Multiset.replicate 2 (b,n)) q,
      B.ρ = C.ρ ∧ B.d = C.d ∧ B.t = C.t ∧ B.m = C.m ∧ B.CaseC := by
  have hne (e : ℕ) (he : C.d ≤ e) : (b,n) ≠ (C.ρ,e) := by
    intro eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact h.elim (fun h' => h' rfl) (by omega)
  have hcount (e : ℕ) (he : C.d ≤ e) :
      (φ + Multiset.replicate 2 (b,n)).count (C.ρ,e) = φ.count (C.ρ,e) := by
    rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right (hne e he), add_zero]
  have hsign (l : ℕ) (hl : C.d < l) (hu : l ≤ C.t) (hp : l % 2 = C.d % 2) :
      q C.ρ l = -q C.ρ (l-2) := by
    rw [hq _ _ (C.mem l hl.le hu hp), hq _ _ (C.mem (l-2) (by omega) (by omega) (by omega))]
    exact C.signs l hl hu hp
  let B : StarChain (φ + Multiset.replicate 2 (b,n)) q :=
    ⟨C.ρ, C.d, C.t, C.hd, C.dt, C.parity,
      fun l hl hu hp => Multiset.mem_add.mpr (.inl (C.mem l hl hu hp)),
      fun l hl hu hp => (hcount l hl.le).trans (C.single l hl hu hp),
      fun l hl hp => fun hm => C.absent l hl hp (Multiset.count_pos.mp (by
        rw [← hcount l (C.dt.trans hl.le)]; exact Multiset.count_pos.mpr hm)), hsign⟩
  have hm : B.m = C.m := hcount C.d le_rfl
  have hv : formalValue q C.ρ (C.d-2) = formalValue p C.ρ (C.d-2) := by
    rcases hc.1 with he | he
    · simp [formalValue, he]
    · simp [formalValue,hq _ _ he]
  refine ⟨B,rfl,rfl,rfl,hm,?_,?_,hm.symm ▸ hc.2.2.1,hm.symm ▸ hc.2.2.2⟩
  · exact hc.1.imp_right (fun h => Multiset.mem_add.mpr (Or.inl h))
  · change q C.ρ C.d = -formalValue q C.ρ (C.d-2)
    rw [hv,hq _ _ (C.mem _ le_rfl C.dt rfl),hc.2.1]

/-- The block identity of `MixedReplacementStatement` for the data of case (4c). -/
private theorem balance (replace : MixedReplacementStatement.{w}) (C : StarChain φ p)
    (hc : C.CaseC) (dual : W → W) (gl : W × ℕ+) (hρ : dual C.ρ = C.ρ)
    (hg : dual gl.1 = gl.1) (h : ∀ z ∈ φ, 0 < z.2 ∧ dual z.1 = z.1) :
    natBlocks (C.mixed dual gl hρ hg).blocks.base +
      (Multiset.replicate (C.m - 2 + 1) (C.ρ,C.d) + {(C.ρ,C.t)}) =
    φ + (if 2 < C.d then Multiset.replicate (C.m - 2) (C.ρ,C.d - 2) else 0) := by
  have hm := hc.2.2.1
  exact (replace (C.mixed dual gl hρ hg) (fun _ => 1) (fun _ _ => True)
    (fun z hz => ⟨(h z hz).1,(h z hz).2,trivial⟩) C.hd C.dt C.parity.symm
    (show C.m = C.m - 2 + 2 by omega) (C.mem _ C.dt le_rfl C.parity) Nat.one_pos).2.1
end MixedEnlargementFamily
open MixedEnlargementFamily

/-- The even rule in a fixed family applies to the enlarged parameter with the same string. -/
theorem mixedEnlargementFamily : MixedEnlargementFamilyStatement.{w,v,g,r} := by
  intro replace char W inst φ p C dual gl hρ hg S σ ξ hc h hφ hσ hp hξ hr hs
  have hq (c : W) (e : ℕ) (he : (c,e) ∈ φ) : S.cotValue ξ c e = p c e := by
    rw [hp c e he, DerivativeSystem.cotValue, DerivativeSystem.cotValue, hr c e he,
      hσ, hξ, unchanged]
  obtain ⟨B,hb,hd,ht,hm,hc'⟩ := enlarge C hc gl.1 gl.2.val h (S.cotValue ξ) hq
  refine ⟨B,hb,hd,ht,hm,hc',?_⟩
  intro D hD
  have hφ' : ∀ z ∈ φ + Multiset.replicate 2 (gl.1,gl.2.val), 0 < z.2 ∧ dual z.1 = z.1 := by
    intro z hz
    rcases Multiset.mem_add.mp hz with hz | hz
    · exact hφ z hz
    · rw [(Multiset.mem_replicate.mp hz).2]
      exact ⟨gl.2.property,hg⟩
  have hρ' : dual B.ρ = B.ρ := by rw [hb,hρ]
  obtain ⟨h0,π,τ,hπ,hτ,hparam,hgen⟩ := char B dual gl hρ' hg S ξ D (fun z hz => (hφ' z hz).1)
    hξ (fun _ _ _ => rfl) hs hD hc'
  rw [hb,hd] at h0
  have he : S.param τ = natBlocks (C.mixed dual gl hρ hg).blocks.base +
      Multiset.replicate 2 (gl.1,gl.2.val) := by
    have h₁ := balance replace C hc dual gl hρ hg hφ
    have h₂ := balance replace B hc' dual gl hρ' hg hφ'
    rw [← hparam,hb,hd,ht,hm] at h₂
    apply add_right_cancel (b := Multiset.replicate (C.m - 2 + 1) (C.ρ,C.d) + {(C.ρ,C.t)})
    rw [h₂,add_right_comm φ,add_right_comm (natBlocks _),h₁]
  refine ⟨h0,π,τ,hπ,hτ,he,?_⟩
  have hmem : (gl.1,gl.2.val) ∈ S.param τ := by rw [he]; simp
  rw [hgen _ _ hmem, JacquetBlocks.shifted, hb, hd]
  exact ite_eq_right (fun hh => h.elim (fun hn => hn hh.1) (fun hn => by have := hh.2.1; omega))

end Langlands.Endoscopy.CoTempered
