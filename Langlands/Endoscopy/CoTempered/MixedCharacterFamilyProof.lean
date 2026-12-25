import Langlands.Endoscopy.CoTempered.MixedCharacterFamily
import Langlands.Endoscopy.CoTempered.JacquetAscentProof

/-! # The tempered tail and its generator values in AGIKMS §7.6 -/

namespace Langlands.Endoscopy.CoTempered
open JacquetBlocks Multiset

universe w v g r

namespace StarChain
variable {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    (C : StarChain φ p) {S : DerivativeSystem.{w,v} W} {σ τ : S.Rep}

omit [DecidableEq W] in
private theorem correction_ne (ψ : Multiset (W × ℕ)) (c : W) (e : ℕ) :
    correction ψ c e ≠ 0 := by
  unfold correction
  split <;> simp

/-- Opposite co-tempered signs preclude the derivative of order `m`. -/
private theorem caseC_vanishing (hS : S.Criterion) (hφ : S.param σ = φ)
    (hp : ∀ c e, (c,e) ∈ φ → p c e = S.cotValue σ c e) (hC : C.CaseC) :
    S.deriv C.ρ C.d σ = none := by
  have hd := C.hd
  have hm := C.mem _ le_rfl C.dt rfl
  have hσ : (C.ρ, C.d) ∈ S.param σ := hφ.symm ▸ hm
  apply (hS.deriv_eq_none_iff σ C.ρ C.d hd hσ).mpr
  have hs := hC.2.1
  rw [hp _ _ hm] at hs
  by_cases h : C.d = 2
  · exact .inr ⟨h, by simpa [h, formalValue, DerivativeSystem.cotValue, correction] using hs⟩
  have hl := Or.resolve_left hC.1 h
  refine .inl ⟨by omega, hφ.symm ▸ hl, fun heq => ?_⟩
  have he : Even (C.d - 2) ↔ Even C.d := by simp only [Nat.even_iff]; omega
  have hc : correction (S.param σ) C.ρ (C.d - 2) = correction (S.param σ) C.ρ C.d := by
    simp only [correction, he]
  rw [formalValue, ite_eq_right (show C.d - 2 ≠ 0 by omega), hp _ _ hl, DerivativeSystem.cotValue,
    DerivativeSystem.cotValue, hc, ← heq, CharZero.eq_neg_self_iff] at hs
  have hz := (mul_eq_zero.mp hs).resolve_left (correction_ne _ _ _)
  have hsquare := hS.gen_sq σ _ _ hσ
  simp [hz] at hsquare

/-- Removing the entire bottom multiplicity creates a gap, and all higher
multiplicities on the line are unchanged. -/
private theorem count_afterEven (e : ℕ) (hle : C.d ≤ e) :
    C.afterEven.count (C.ρ,e) = φ.count (C.ρ,e) - (if C.d = e then C.m else 0) := by
  have hd := C.hd
  have hn : C.d - 2 ≠ e := by omega
  unfold afterEven added
  split <;> simp [count_sub, count_replicate, hn]

private theorem balance_afterEven :
    C.afterEven + replicate C.m (C.ρ,C.d) = φ + added C.ρ C.d (C.m - 2) := by
  rw [afterEven, add_right_comm, tsub_add_cancel_of_le]
  exact le_count_iff_replicate_le.mp le_rfl

/-- Compare the positive-length base of the mixed parameter using only positivity
and the endpoint counts. -/
private theorem balance_mixed (dual : W → W) (gl : W × ℕ+)
    (hρ : dual C.ρ = C.ρ) (hg : dual gl.1 = gl.1)
    (hpos : ∀ z ∈ φ, 0 < z.2) (hm : 1 < C.m) :
    MixedReplacement.natBlocks (C.mixed dual gl hρ hg).blocks.base + removedA C.ρ C.d C.t C.m =
      φ + added C.ρ C.d (C.m - 2) := by
  let R := C.mixed dual gl hρ hg
  have hr : R.removed = removedA C.ρ C.d C.t C.m := by
    change replicate (C.m - 2 + 1) (C.ρ,C.d) + {(C.ρ,C.t)} = _
    rw [show C.m - 2 + 1 = C.m - 1 by omega]
    rfl
  have hb : MixedReplacement.natBlocks R.blocks.base = R.φ - R.removed + R.lower := by
    simp only [MixedReplacement.natBlocks, MixedReplacement.blocks, map_map]
    refine (map_congr rfl ?_).trans (map_id' _)
    intro z hz
    refine Prod.ext rfl (PNat.toPNat'_coe ?_)
    rcases mem_add.mp hz with hz | hz
    · exact hpos z (mem_of_le (Multiset.sub_le_self _ _) hz)
    · unfold MixedReplacement.lower at hz
      split at hz
      · obtain ⟨_, rfl⟩ := mem_replicate.mp hz
        exact Nat.sub_pos_of_lt (by assumption)
      · exact (notMem_zero _ hz).elim
  have hle := removedA_le (m := C.m) (d := C.d) rfl (C.mem _ C.dt le_rfl C.parity)
  rw [hr, show R.φ = φ from rfl] at hb
  rw [hb, add_right_comm, tsub_add_cancel_of_le hle]
  rfl

/-- The co-tempered correction cancels across the ascent above `d`. The block
used for the tail restriction is present even in the shifted branch. -/
private theorem gen_after_ascent {σ' : S.Rep} (hdt : C.d + 2 ≤ C.t)
    (hsingle : ∀ l, C.d < l → l ≤ C.t → l % 2 = C.d % 2 → (S.param τ).count (C.ρ,l) = 1)
    (hgen : ∀ c e, (c,e) ∈ S.param τ → S.gen τ c e = S.gen σ c e)
    (hres : S.param σ' = residualA (S.param τ) C.ρ (C.d + 2) C.t 1)
    (hval : ∀ c e, (c,e) ∈ S.param σ' →
      S.cotValue σ' c e = shifted (S.cotValue τ) C.ρ (C.d + 2) C.t c e)
    (c : W) (e : ℕ) (hc : (c,e) ∈ S.param σ') :
    S.gen σ' c e = shifted (S.gen σ) C.ρ (C.d + 2) C.t c e := by
  have hd := C.hd
  have hfirst := hsingle _ (by omega) hdt (by omega)
  have htop := hsingle _ (by omega) le_rfl C.parity
  have hmem : (C.ρ,C.t) ∈ S.param τ := count_pos.mp (by omega)
  have hcor : correction (S.param σ') c e = correction (S.param τ) c e := by
    rw [hres]
    exact correction_residualA hfirst one_pos hmem (by omega) (by intro h; omega)
  have hv := hval c e hc
  rw [DerivativeSystem.cotValue, hcor, shifted] at hv
  apply mul_left_cancel₀ (correction_ne (S.param τ) c e)
  rw [hv, shifted]
  split
  · next h =>
    obtain ⟨rfl, hle, hlt, hpar⟩ := h
    have hs := hsingle (e+2) (by omega) hlt (by omega)
    have hm : (C.ρ,e+2) ∈ S.param τ := count_pos.mp (by omega)
    have he : Even (e+2) ↔ Even e := by simp only [Nat.even_iff]; omega
    rw [DerivativeSystem.cotValue, hgen _ _ hm]
    simp only [correction, he]
  · next h =>
    rw [hres, mem_residualA hfirst one_pos (fun _ => htop)] at hc
    rcases hc with ⟨hm,_⟩ | ⟨_, he⟩
    · rw [DerivativeSystem.cotValue, hgen c e hm]
    · obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      exact (h ⟨h₁,by omega,by omega,by omega⟩).elim

end StarChain

/-- The derivative of order `m-1` supplies the tempered tail for case (4c).
The full derivatives above the gap give the parameter and character of `σ₀'`. -/
theorem mixedCharacterFamily : MixedCharacterFamilyStatement.{w,v,g,r} := by
  intro W _ φ p C dual gl hρ hg S σ D hpos hφ hp hS hRule hC
  have hzero := C.caseC_vanishing hS hφ hp hC
  have hm := hC.2.2.1
  obtain ⟨τ, htail⟩ := hRule hm hC.2.2.2 hzero
  have hτ := htail.choose
  have hgen := htail.choose_spec.1
  have hbal := (C.balance_mixed dual gl hρ hg hpos hm).trans C.balance_afterEven.symm
  rw [← hτ] at hbal
  by_cases he : C.d = C.t
  · refine ⟨hzero, τ, τ, htail, by simp [StarChain.ascendTail, he], ?_, ?_⟩
    · rw [← he, removedA, add_comm (replicate (C.m - 1) _), singleton_add,
        ← replicate_succ, Nat.sub_add_cancel (by omega)] at hbal
      exact (add_right_cancel hbal).symm
    · intro c e hc
      rw [shifted, ite_eq_right (by omega)]
      exact hgen c e hc
  have hd := C.hd
  have hle := C.dt
  have hpar := C.parity
  have hdt : C.d + 2 ≤ C.t := by omega
  have hsingle : ∀ l, C.d < l → l ≤ C.t → l % 2 = C.d % 2 → (S.param τ).count (C.ρ,l) = 1 := by
    intro l hl hlt hmod
    rw [hτ, C.count_afterEven l hl.le, ite_eq_right hl.ne, Nat.sub_zero]
    exact C.single _ hl hlt hmod
  have hfirst := hsingle _ (by omega) hdt (by omega)
  have hmem : (C.ρ,C.d+2) ∈ S.param τ := count_pos.mp (by omega)
  have hnz : S.deriv C.ρ (C.d+2) τ ≠ none := by
    apply DerivativeSystem.first_nonzero hS (by omega) hmem
    rintro (h | h)
    · omega
    · rw [Nat.add_sub_cancel, hτ, ← count_pos, C.count_afterEven _ le_rfl,
        ite_eq_left rfl, StarChain.m, Nat.sub_self] at h
      omega
  have hend : C.d + 2 + 2 * ((C.t - (C.d + 2)) / 2) = C.t := by omega
  obtain ⟨σ', hasc, hres, hval⟩ := jacquetAscent S hS τ C.ρ (C.d+2)
    ((C.t - (C.d + 2)) / 2) (by omega) hmem hnz
    (fun i _ hi => hsingle _ (by omega) (by omega) (by omega)) (by intro h; omega)
  rw [hend, hfirst] at hres
  rw [hend] at hval
  refine ⟨hzero, τ, σ', htail, ?_, ?_, C.gen_after_ascent hdt hsingle hgen hres hval⟩
  · rwa [StarChain.ascendTail, ite_eq_right he]
  · have htop := hsingle _ (by omega) le_rfl hpar
    have ht : (C.ρ,C.t) ∈ S.param τ := count_pos.mp (by omega)
    have hstep : S.param σ' + {(C.ρ,C.t)} = S.param τ + {(C.ρ,C.d)} := by
      rw [hres]
      simpa only [removedA, added, show 2 < C.d + 2 by omega, ite_true, Nat.add_sub_cancel,
        Nat.sub_self, replicate_zero, zero_add, replicate_one] using balanceA hfirst ht
    apply add_right_cancel (b := removedA C.ρ C.d C.t C.m)
    rw [hbal, removedA, add_comm (replicate (C.m-1) _), ← add_assoc, hstep, add_assoc,
      singleton_add, ← replicate_succ, Nat.sub_add_cancel (by omega)]

end Langlands.Endoscopy.CoTempered
