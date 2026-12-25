import Langlands.Endoscopy.CoTempered.MixedDescent

/-! # Passage from the negative string to the inner tempered chain -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open MixedEndpoint MixedOccurrence MixedGap
open scoped Classical
universe u v w j a i o r
namespace MixedDescent

variable {U : Type a}

private theorem kills_of_support (P : Module.End ℕ (U →₀ ℕ)) {v : U →₀ ℕ} {z : U}
    (h : v z ≠ 0) (hv : P v = 0) : P (atom z) = 0 := by
  have he : atom z ≤ v := by
    intro a
    by_cases ha : z = a
    · subst a
      simp only [atom, Finsupp.single_eq_same]
      omega
    · simp [atom, ha]
  obtain ⟨w,hw⟩ := exists_add_of_le he
  rw [hw,map_add] at hv
  exact le_antisymm ((show P (atom z) ≤ P (atom z) + P w from le_self_add).trans_eq hv) zero_le

private theorem include_last (D : ℕ → Module.End ℕ (U →₀ ℕ)) {t : ℕ} (ht : 2 ≤ t) (l : ℕ) :
    above D (t-2) (l+1) = D t ^ 2 * above D t l := by
  induction l with
  | zero => simp [above, Nat.sub_add_cancel ht]
  | succ l ih =>
    rw [above, ih, mul_assoc, show t - 2 + 2*(l+1+1) = t + 2*(l+1) by omega]
    rfl

variable {W : Type w} {X : JacquetSpectrum.{w,j,a} W} {b : W} {n d t : ℕ}
  {G Q : ℕ → Module.End ℕ (X.U →₀ ℕ)} {L : Module.End ℕ (X.U →₀ ℕ)}
  {σ τ : X.Rep} {T η : X.U}

private theorem normalize {s : ℕ} (M : Steps.{w,j,a,i,o,r} X b n s G Q L σ T)
    (l : ℕ) (hu : s + 2*l ≤ n) (z : X.U →₀ ℕ) :
    above (X.jac b) s l z = 2 ^ l • descend Q s l z := by
  induction l generalizing z with
  | zero => simp [above,descend]
  | succ l ih =>
    rw [above, descend, Module.End.mul_apply, Module.End.mul_apply,
      M.divided _ (by omega) hu (by omega), map_smul, ih (by omega), smul_smul, pow_succ']

variable (M : Data.{w,j,a,i,o,r} X b n d t G Q L σ τ T η)
include M

private theorem reduced (e : ℕ) (he : t ≤ e) (hp : e % 2 = d % 2) :
    X.jac b e (atom (X.code σ)) = 0 := by
  have h := M.bound e he hp
  rw [Multiset.count_eq_zero_of_notMem (M.absent e he hp), zero_add,
    JacquetSpectrum.power, pow_one] at h
  exact h

private theorem mixed (hdt : d ≤ t) (e : ℕ) (he : t ≤ e) (hp : e % 2 = d % 2) :
    X.jac b e (atom T) = 0 := by
  by_cases h : d < e
  · apply kills_of_support _ M.base
    rw [M.commute e h he hp, reduced M e he hp, map_zero]
  · obtain ⟨R,B,temp,w,⟨Z⟩⟩ := M.endpoint (by omega)
    rw [show e = d by omega]
    exact Z.reduced

private theorem steps (hdt : d ≤ t) {s : ℕ} (hs : d ≤ s) (hp : s % 2 = d % 2)
    (ht : t ≤ s + 2) : Steps.{w,j,a,i,o,r} X b n s G Q L σ T := by
  refine ⟨fun e he hu h => M.param e (by omega) hu (by omega),
    fun e he hu h => M.top e (by omega) hu (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he hu h
    exact M.absent e (by omega) (by omega)
  · intro e he hu h
    exact reduced M e (by omega) (by omega)
  · intro e he hu h
    exact mixed M hdt e (by omega) (by omega)
  · intro e he hu h
    exact M.pair e (by omega) (by omega) hu (by omega)
  · intro e he hu h
    exact M.divided e (by omega) (by omega) hu (by omega)
  · intro e he hu h
    exact M.commute e (by omega) (by omega) (by omega)
end MixedDescent
open MixedDescent

/-- The last length is treated by the mixed row when the endpoints coincide,
and by one more ordinary divided derivative when they are distinct. -/
theorem mixedDescent : MixedDescentStatement.{u,v,w,j,a,i,o,r} := by
  intro points runs occ gap endpoint p inst F K ρ x W X b n d t G Q L σ τ N A H J c z w'
    hd hdt htn htd hnt hx hz hw hA M
  have h := occ points runs F K ρ x N (X.jac b) A n t H J c z w' (hd.trans hdt) htn hnt
    hx hz hw hA (fun e he hp => mixed M hdt e he (hp.trans htd))
  refine ⟨M.param n (hdt.trans htn) le_rfl (hnt.trans htd) τ M.induced, ?_, ?_⟩
  · intro eq
    subst t
    obtain ⟨R,B,temp,v,hrow⟩ := M.endpoint rfl
    have S := steps M le_rfl (s := d) le_rfl rfl (by omega)
    have E := (gap X b n d G Q L σ (A z) hd htn hnt S).1 (M.absent d le_rfl rfl)
    have hn := h.2 (descend Q d ((n-d)/2)) (normalize S _ (by omega) _)
    obtain ⟨π,hπ,_,h0⟩ := endpoint X.system X.code temp b n d (X.jac b d) (G d) L R B
      (G n) (descend Q d ((n-d)/2)) (X.code σ) (A z) v (A w') τ hd htn hnt hrow E
      M.induced M.head M.member hn
    exact ⟨π,hπ,h0⟩
  · intro hlt
    have S := steps M hdt (s := t-2) (by omega) (by omega) (by omega)
    apply (gap X b n (t-2) G Q L σ (A z) (by omega) (by omega) (by omega) S).2 τ (A w')
      M.induced M.head
    intro he
    have hh := normalize S ((n-(t-2))/2) (by omega) (atom (A w'))
    rw [he, smul_zero, show (n-(t-2))/2 = (n-t)/2+1 by omega,
      include_last _ (hd.trans hdt), Module.End.mul_apply] at hh
    exact h.1 hh

end Langlands.Endoscopy.CoTempered
