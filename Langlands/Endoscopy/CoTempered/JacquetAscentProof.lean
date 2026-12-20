import Langlands.Endoscopy.CoTempered.JacquetAscent

/-! # Nonvanishing and character transport for the ascending string -/

namespace Langlands.Endoscopy.CoTempered
open JacquetBlocks Multiset
universe w v

namespace DerivativeSystem
variable {W : Type w} [DecidableEq W] {S : DerivativeSystem.{w,v} W}
    {σ τ : S.Rep} {ρ : W} {d : ℕ}

/-- Read the character at a surviving occurrence from the corresponding source
block. If a shortened block lands on a pre-existing block, use the former. -/
theorem cot_deriv (hS : S.Criterion) (hd : 2 ≤ d) (hm : (ρ,d) ∈ S.param σ)
    (heven : d = 2 → ∀ e, (ρ,e) ∈ S.param σ → 0 < e ∧ Even e)
    (h : S.deriv ρ d σ = some τ) (c : W) (e : ℕ) (hc : (c,e) ∈ S.param τ) :
    (2 < d ∧ c = ρ ∧ e+2 = d ∧ S.cotValue τ c e = S.cotValue σ ρ (e+2)) ∨
    (¬(c = ρ ∧ e+2 = d) ∧ (c,e) ∈ S.param σ ∧ S.cotValue τ c e = S.cotValue σ c e) := by
  have hp := count_pos.mpr hm
  have hl := hS.param_deriv σ τ ρ d hd hm h
  have hmem := mem_lowerBlocks.mp (hl ▸ hc : (c,e) ∈ lowerBlocks ρ d (S.param σ))
  have hcor : correction (S.param τ) c e = correction (S.param σ) c e := by
    rw [hl, first_lowering rfl hp]
    apply correction_residualA rfl hp hm hd
    rintro rfl rfl
    rcases hmem with ⟨hmem,_⟩ | ⟨ht,_⟩
    · exact (heven rfl e hmem).2
    · omega
  by_cases hu : 2 < d ∧ c = ρ ∧ e+2 = d
  · left
    refine ⟨hu.1,hu.2.1,hu.2.2,?_⟩
    obtain ⟨hg,rfl,rfl⟩ := hu
    have he := hS.gen_deriv_lowered σ τ c (e+2) hg hm h
    rw [Nat.add_sub_cancel] at he
    have hev : Even (e+2) ↔ Even e := by simp only [Nat.even_iff]; omega
    rw [cotValue,cotValue,hcor,he]
    simp only [correction,hev]
  · right
    rcases hmem with ⟨ho,hn⟩ | ⟨hg,_,he⟩
    · have he : S.cotValue τ c e = S.cotValue σ c e := by
        rw [cotValue,cotValue,hcor,hS.gen_deriv_other σ τ ρ d hd hm h c e ho hn]
      refine ⟨?_,ho,he⟩
      rintro ⟨rfl,rfl⟩
      have hzero : e = 0 := by
        by_contra hn
        exact hu ⟨by omega, rfl, rfl⟩
      exact (Nat.ne_of_gt (heven (by omega) e ho).1) hzero
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact (hu ⟨hg,rfl,by omega⟩).elim

end DerivativeSystem

theorem jacquetAscent : JacquetAscentStatement.{w,v} := by
  intro W _ S hS σ ρ d k hd hm hne hsingle heven
  have hp := count_pos.mpr hm
  induction k with
  | zero =>
    cases h : S.deriv ρ d σ with
    | none => exact (hne h).elim
    | some τ =>
      simp only [Nat.mul_zero, Nat.add_zero]
      refine ⟨τ,h,(hS.param_deriv σ τ ρ d hd hm h).trans (first_lowering rfl hp),?_⟩
      intro c e hc
      rcases DerivativeSystem.cot_deriv hS hd hm heven h c e hc with
        ⟨_,rfl,rfl,he⟩ | ⟨hn,_,he⟩
      · simpa [shifted] using he
      · rw [he, shifted, ite_eq_right]
        exact fun ⟨heq,h₁,h₂,_⟩ => hn ⟨heq,le_antisymm h₂ h₁⟩
  | succ k ih =>
    obtain ⟨τ,ht,hφ,hv⟩ := ih (fun i hi hi' => hsingle i hi (by omega))
    have hle : d ≤ d+2*k := by omega
    have hs : d ≠ d+2*k → (S.param σ).count (ρ,d+2*k) = 1 :=
      fun hn => hsingle k (by omega) (by omega)
    have hn : (S.param σ).count (ρ,d+2*k+2) = 1 := by
      simpa only [Nat.mul_succ,← Nat.add_assoc] using hsingle (k+1) (by omega) le_rfl
    obtain ⟨hmiss,hcount⟩ := next_counts rfl hp hd hle hs
    rw [← hφ] at hmiss hcount
    have hmem : (ρ,d+2*k+2) ∈ S.param τ := by
      rw [← count_pos, hcount, hn]
      decide
    have hgt : 2 ≤ d+2*k+2 := by omega
    have hnz : S.deriv ρ (d+2*k+2) τ ≠ none := by
      intro h0
      rcases (hS.deriv_eq_none_iff τ ρ _ hgt hmem).mp h0 with ⟨_,hu,_⟩ | ⟨heq,_⟩
      · rw [Nat.add_sub_cancel] at hu
        exact hmiss hu
      · omega
    cases h : S.deriv ρ (d+2*k+2) τ with
    | none => exact (hnz h).elim
    | some υ =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      refine ⟨υ,?_,?_,?_⟩
      · rw [DerivativeSystem.ascend, ht, Option.bind_some, Nat.mul_succ, ← Nat.add_assoc]
        exact h
      · rw [hS.param_deriv _ _ _ _ hgt hmem h, hφ]
        exact next_lowering rfl hp hd hle hs hn
      · intro c e hc
        rcases DerivativeSystem.cot_deriv hS hgt hmem (by intro h; omega) h c e hc with
          ⟨_,heq,he,he'⟩ | ⟨hne',hmem',he'⟩
        · rw [he', he, hv _ _ hmem, shifted, ite_eq_right (by omega), shifted, ite_eq_left]
          · rw [he]
          · exact ⟨heq,by omega,by omega,by omega⟩
        · rw [he', hv _ _ hmem', shifted, shifted]
          by_cases heq : c = ρ
          · have hh : e+2 ≠ d+2*k+2 := fun he => hne' ⟨heq,he⟩
            simp only [heq, true_and]
            split_ifs <;> first | rfl | omega
          · simp [heq]

end Langlands.Endoscopy.CoTempered
