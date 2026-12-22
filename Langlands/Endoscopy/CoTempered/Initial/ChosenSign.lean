import Langlands.Endoscopy.CoTempered.Initial.HalfChain
import Langlands.Endoscopy.CoTempered.Initial.Factors

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open ECR Finsupp
open scoped Classical

universe w e a b p₁ p₂ r₁ r₂ o₁ o₂
variable {W : Type w} {U : Type a} {S : DerivativeSystem.{w,e} W}
  {j : S.Rep ↪ U} {D D' : W → ℕ → Module.End ℕ (U →₀ ℕ)} {A : Equiv.Perm U}

namespace Setting

/-- Restrict occurrences to the chosen highly non-tempered summand. -/
def chosen (M : Setting.{w,e,b} S) (π : M.Summand) : Setting.{w,e,b} S :=
  { M with IsHNT := fun p => p = π ∧ M.IsHNT p }

theorem chosen_inputs (M : Setting.{w,e,b} S) (π : M.Summand)
    (htop : ∀ σ c d, 2 ≤ d → (c,d) ∈ S.param σ →
      ∃ B : FullBlock.{w,e,a,p₁,p₂,r₁,r₂,o₁,o₂} S σ (j σ) (D c d) c d, B.Output j)
    (hS : S.Criterion) (hB : M.initialBlocks)
    (hcase : ¬ (¬Even M.n ∧ ∀ d, (M.b,d) ∉ M.φ₀))
    (hpos : ¬(∃ d, (M.b,d) ∈ M.φ₀ ∧ M.n ≤ d) → 0 < (M.n-M.dLow)/2 →
      doubleJacquet D M.b M.n ((M.n-M.dLow)/2) (single (j (M.dual π)) 1) ≠ 0) :
    (M.chosen π).Inputs := by
  refine initialInputs_of_jacquet j D htop hS _ hB ?_ ?_
  · intro p hp
    rw [hp.1]
    exact hpos
  · exact fun hn ha => (hcase ⟨hn,ha⟩).elim

end Setting

namespace EmptyLine

private theorem descend (hS : S.Criterion)
    (hfull : ∀ σ τ c d, 3 ≤ d → (S.param σ).count (c,d) = 2 → S.deriv c d σ = some τ →
      (D c d ^ 2) (single (j σ) 1) = single (j τ) 2)
    {φ : Multiset (W × ℕ)} {c : W} (ha : ∀ d, (c,d) ∉ φ)
    (k : ℕ) (σ : S.Rep) (hp : S.param σ = φ + Multiset.replicate 2 (c,2*k+1)) :
    ∃ τ, pairJacquet D c k (single (j σ) 1) = single (j τ) (2^k) ∧
      S.param τ = φ + Multiset.replicate 2 (c,1) ∧
      (∀ x d, (x,d) ∈ φ → S.gen τ x d = S.gen σ x d) ∧
      S.gen τ c 1 = S.gen σ c (2*k+1) := by
  induction k generalizing σ with
  | zero => exact ⟨σ, by simp [pairJacquet],hp,fun _ _ _ => rfl,rfl⟩
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+3 by omega] at hp ⊢
    let d := 2*k+3
    have hd : 3 ≤ d := by unfold d; omega
    change S.param σ = φ + Multiset.replicate 2 (c,d) at hp
    have hm : (c,d) ∈ S.param σ := by rw [hp]; simp
    have hgap : (c,d-2) ∉ S.param σ := by
      rw [hp,Multiset.mem_add]
      exact not_or.mpr ⟨ha _, by simp [show d-2 ≠ d by omega]⟩
    have hne : S.deriv c d σ ≠ none := by
      intro hz
      rcases (hS.deriv_eq_none_iff σ c d (by omega) hm).mp hz with h | h
      · exact hgap h.2.1
      · exact (by omega : d ≠ 2) h.1
    obtain ⟨τ,ht⟩ := Option.ne_none_iff_exists'.mp hne
    have hc : (S.param σ).count (c,d) = 2 := by
      rw [hp, Multiset.count_add, Multiset.count_eq_zero.mpr (ha d),zero_add,
        Multiset.count_replicate_self]
    have he : d - 2 = 2*k+1 := by unfold d; omega
    have hp' : S.param τ = φ + Multiset.replicate 2 (c,2*k+1) := by
      have hf : φ.filter (· ≠ (c,d)) = φ :=
        Multiset.filter_eq_self.mpr fun _ hx h => ha d (h ▸ hx)
      rw [hS.param_deriv σ τ c d (by omega) hm ht,lowerBlocks, hc, hp, he]
      simp [show 2 < d from hd, Multiset.filter_add, hf, Multiset.replicate_succ]
    obtain ⟨τ',hJ,hp'',ho,hg⟩ := ih τ hp'
    refine ⟨τ',?_,hp'',?_,hg.trans ?_⟩
    · rw [pairJacquet, Module.End.mul_apply, hfull σ τ c _ hd hc ht,
        show single (j τ) (2 : ℕ) = (2 : ℕ) • single (j τ) 1 by simp [Finsupp.smul_single],
        map_smul,hJ,Finsupp.smul_single,smul_eq_mul,pow_succ']
    · intro x a hx
      exact (ho x a hx).trans (hS.gen_deriv_other σ τ c d (by omega) hm ht x a
        (by rw [hp]; exact Multiset.mem_add.mpr (.inl hx)) (fun h => ha d (h ▸ hx)))
    · rw [← he]
      exact hS.gen_deriv_lowered σ τ c d hd hm ht

private theorem reduced (M : Setting.{w,e,b} S) (hS : S.Criterion) (hr : M.initialBlocks)
    (τ : S.Rep) (hp : S.param τ = M.φ₀ + Multiset.replicate 2 (M.b,1))
    (ho : ∀ c d, (c,d) ∈ M.φ₀ → S.gen τ c d = S.gen M.σ₀ c d) :
    InitialReduced S τ := by
  intro c d hd hm
  have he : d ≠ 1 := by omega
  have hx : (c,d) ∈ M.φ₀ := by simpa [hp,he] using hm
  obtain ⟨hc,hz⟩ := hr _ _ hd hx
  refine ⟨by simpa [hp, Multiset.count_add, Multiset.count_replicate, he] using hc, ?_⟩
  apply (hS.deriv_eq_none_iff τ c d hd hm).mpr
  have h := (hS.deriv_eq_none_iff M.σ₀ c d hd (by rw [M.param₀]; exact hx)).mp hz
  rw [M.param₀] at h
  rw [ho c d hx]
  rcases h with ⟨hl,hp',hne⟩ | ⟨rfl,hg⟩
  · exact .inl ⟨hl,by rw [hp]; exact Multiset.mem_add.mpr (.inl hp'),by rw [ho c _ hp']; exact hne⟩
  · exact .inr ⟨rfl,(ho _ _ hx).trans hg⟩

/-- In the odd case on an empty line the pair descends without meeting
any old block. The residual and ambient values are both the negative
of the original generator, whichever summand was chosen. -/
theorem comparison (M : Setting.{w,e,b} S) (hS : S.Criterion) (hr : M.initialBlocks)
    (π : M.Summand) (hn : ¬Even M.n) (ha : ∀ d, (M.b,d) ∉ M.φ₀)
    (hfull : ∀ σ τ c d, 3 ≤ d → (S.param σ).count (c,d) = 2 → S.deriv c d σ = some τ →
      (D c d ^ 2) (single (j σ) 1) = single (j τ) 2)
    (hdual : ∀ d, 3 ≤ d → AubertDerivative A (D M.b d) (D' M.b d))
    (res : U → S.Rep)
    (hmove : ∀ q, pairJacquet D' M.b (M.n/2) (single (A (j (M.dual π))) 1) =
        single q (2 ^ (M.n/2)) → res q = res (A (j (M.dual π))))
    (hAM : ∀ τ, S.param τ = M.φ₀ + Multiset.replicate 2 (M.b,1) →
      InitialReduced S τ → (M.b,1) ∈ S.param τ →
      S.gen (res (A (j τ))) M.b 1 =
        if Even ((S.param τ).count (M.b,1)) then -S.gen τ M.b 1 else S.gen τ M.b 1) :
    initialSign M.φ₀ M.b M.n =
      M.p π M.b M.n / S.gen (res (A (j (M.dual π)))) M.b 1 := by
  have he : 2*(M.n/2)+1 = M.n := by obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp hn; omega
  obtain ⟨τ,hJ,hp,ho,hg⟩ := descend hS hfull ha (M.n/2) (M.dual π)
    (by rw [he]; exact M.param π)
  rw [he] at hg
  have hl := reduced M hS hr τ hp fun c d h => (ho c d h).trans (M.restrict π c d h)
  have ht := (pairTransport M.b hdual (M.n/2)).power_single_iff 1 (j (M.dual π))
    (j τ) (2 ^ (M.n/2))
  rw [pow_one, pow_one] at ht
  have hτ := hAM τ hp hl (by rw [hp]; simp)
  rw [hmove _ (ht.mp hJ),hp,Multiset.count_add,Multiset.count_eq_zero.mpr (ha 1),
    Multiset.count_replicate_self,zero_add,ite_eq_left (by decide : Even 2), hg] at hτ
  have h0 : baseCount M.φ₀ M.b = 0 := by
    simp only [baseCount,Multiset.count_eq_zero,Multiset.mem_map]
    rintro ⟨⟨c,d⟩,hc,rfl⟩
    exact ha d hc
  have hne : S.gen (M.dual π) M.b M.n ≠ 0 := by
    have hs := hS.gen_sq (M.dual π) M.b M.n ((M.mem_param π).mpr (.inr rfl))
    exact fun hz => by simp [hz] at hs
  rw [initialSign_other _ _ _ (fun d hd => (ha d hd).elim),hτ,
    M.pairing π M.b M.n M.gl_mem,correction,baseCount_add_pair,h0,ite_eq_right hn]
  simp [hne]

end EmptyLine
end Langlands.Endoscopy.CoTempered
