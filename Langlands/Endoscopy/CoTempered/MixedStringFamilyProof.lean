import Langlands.Endoscopy.CoTempered.MixedStringFamily

/-! # Following the non-tempered constituent through the higher derivatives -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet MixedTail MixedEndpoint ECR Finsupp
open scoped Classical
universe w v a i o r g₀ r₀ g f
namespace MixedString

variable {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    {X : JacquetSpectrum.{w,v,a} W} {C : StarChain φ p} {σ : X.Rep}
    {L : Module.End ℕ (X.U →₀ ℕ)}
    {D : MixedTail.FamilyData.{w,v,a,i,o,r,g₀,r₀,g,f} X C σ L}
    (H : FamilyData X C σ L D) (hs : X.system.Criterion)

private theorem preimage {U : Type a} (J : Module.End ℕ (U →₀ ℕ)) (v : U →₀ ℕ) (u : U)
    (hn : J v u ≠ 0) : ∃ z, v z ≠ 0 ∧ J (atom z) u ≠ 0 := by
  rw [← sum_single v, Finsupp.sum, map_sum, finsetSum_apply] at hn
  obtain ⟨z,hz,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  refine ⟨z,mem_support_iff.mp hz,fun he => h ?_⟩
  rw [← smul_single_one,map_smul,Finsupp.smul_apply,show J (single z 1) u = 0 from he,smul_zero]

private theorem exact_step {U : Type a} {J G : Module.End ℕ (U →₀ ℕ)}
    (cusp : CuspidalDerivative J G) (v : U →₀ ℕ) {z u : U}
    (hz : v z ≠ 0) (hu : J (atom z) u ≠ 0) (h2 : (J ^ 2) v = 0) :
    J (atom z) = atom u := by
  have le : atom z ≤ v := single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hz)
  obtain ⟨b,hb⟩ := exists_add_of_le le
  rw [hb,map_add,Finsupp.add_eq_zero_iff] at h2
  have hn : (J ^ 1) (atom z) ≠ 0 := by
    rw [pow_one]
    exact fun he => hu (by rw [he]; rfl)
  obtain ⟨q,hq⟩ := cusp.highest 1 z h2.1 hn (by simp)
  rw [pow_one,Nat.factorial_one,one_smul] at hq
  have he : u = q := by
    by_contra h
    exact hu (by rw [atom,hq,single_eq_of_ne h])
  exact he.symm ▸ hq

private theorem higher_count (ψ : Multiset (W × ℕ)) (b : W) (e n : ℕ) (he : e < n) :
    (lowerBlocks b e ψ).count (b,n) = ψ.count (b,n) := by
  rw [lowerBlocks, Multiset.count_add]
  refine (congrArg (· + _) (@Multiset.count_filter_of_pos _ _ _ (_) _ _ ?_)).trans ?_
  · exact fun h => he.ne' (congrArg Prod.snd h)
  split
  · rw [Multiset.count_replicate,ite_eq_right (show (b,e-2) ≠ (b,n) from
      fun h => (show e-2 ≠ n by omega) (congrArg Prod.snd h)), Nat.add_zero]
  · simp

private theorem count_one {ξ : X.Rep} {j : ℕ} (h : Remainder X C j (X.code ξ))
    (le : C.d + 2*(j+1) ≤ C.t) :
    (X.param ξ).count (C.ρ,C.d + 2*(j+1)) = 1 := by
  obtain ⟨z,hz,h⟩ := h
  rw [← X.code.injective hz]
  exact h _ (by omega) le (by omega)

include hs in
private theorem next {ξ τ : X.Rep} {j : ℕ} (h : Remainder X C j (X.code ξ))
    (le : C.d + 2*(j+1) ≤ C.t)
    (hτ : X.system.deriv C.ρ (C.d + 2*(j+1)) ξ = some τ) :
    Remainder X C (j+1) (X.code τ) ∧
    X.jac C.ρ (C.d + 2*(j+1)) (atom (X.code ξ)) = atom (X.code τ) := by
  let e := C.d + 2*(j+1)
  have hc : (X.param ξ).count (C.ρ,e) = 1 := count_one h le
  have hj := (X.single_eq_some_iff C.ρ e ξ ((X.param ξ).count (C.ρ,e)) τ).mp hτ
  rw [JacquetSpectrum.power,hc,pow_one,Nat.factorial_one] at hj
  refine ⟨⟨τ,rfl,?_⟩,hj⟩
  have hmem : (C.ρ,e) ∈ X.param ξ := Multiset.count_pos.mp (hc ▸ Nat.zero_lt_one)
  have hparam : X.param τ = lowerBlocks C.ρ e (X.param ξ) :=
    hs.param_deriv ξ τ C.ρ e (by unfold e; omega) hmem hτ
  obtain ⟨z,hz,h⟩ := h
  intro n hn ht hp
  rw [hparam,higher_count _ _ _ _ hn,← X.code.injective hz]
  exact h _ (by omega) ht hp

include H hs in
private theorem preserves {z u : X.U} {j : ℕ} (le : C.d + 2*(j+1) ≤ C.t)
    (hu : X.jac C.ρ (C.d + 2*(j+1)) (atom z) u ≠ 0) (hz : Remainder X C j z) :
    Remainder X C (j+1) u := by
  obtain ⟨ξ,rfl,hξ⟩ := hz
  let e := C.d + 2*(j+1)
  have hr : Remainder X C j (X.code ξ) := ⟨ξ,rfl,hξ⟩
  have hc : (X.param ξ).count (C.ρ,e) = 1 := count_one hr le
  obtain ⟨T⟩ := ((H.higher e (by unfold e; omega) le (by unfold e; omega)).2 ξ hc).1
  obtain ⟨b,hb⟩ := T.of_nonzero (by
    rw [JacquetSpectrum.power,hc,pow_one]
    exact fun h => hu (by change X.jac C.ρ e (single (X.code ξ) 1) u = 0; rw [h]; rfl))
  obtain ⟨hn,hj⟩ := next hs hr le hb
  have eq : u = X.code (T.target b) := by
    by_contra h
    exact hu (by rw [hj,atom,single_eq_of_ne h])
  exact eq.symm ▸ hn

include H in
private theorem initial (hφ : X.param σ = φ) (hc : C.CaseC)
    (hz : X.system.deriv C.ρ C.d σ = none) {π : X.Rep} (hπ : D.even.Tail σ π) :
    Remainder X C 0 (X.code π) ∧
    ∀ u, L (atom (X.code π)) u ≠ 0 → ¬ Remainder X C 0 u →
      X.power C.ρ C.d σ (C.m-1) = single u (C.m-1).factorial := by
  have h0 := D.top.none_iff.mp hz
  rw [hφ] at h0
  obtain ⟨_,z,_,_,h⟩ := D.P.even_single hc.2.2.2 h0 D.cusp
  have hz' : X.power C.ρ C.d σ (C.m-1) z ≠ 0 := by
    rw [JacquetSpectrum.power,h,single_eq_same]
    exact Nat.factorial_ne_zero _
  obtain ⟨b,rfl⟩ := D.E.targetRank z hz'
  obtain ⟨hp,_,hmem,q,_,hq,hd⟩ := hπ
  have hw : D.E.derivative = single b.val 1 := by
    change embDomain (Function.Embedding.subtype _) (DerivativeRank.integralCoeff
      (X.jac C.ρ C.d) (C.m-1) X.code D.E.tgt σ) = _
    rw [(DerivativeRank.divided_single h).1,embDomain_single]
    rfl
  have he : b.val = q.val := single_left_injective (one_ne_zero : (1:ℤ) ≠ 0) (hw.symm.trans hd)
  constructor
  · refine ⟨π,rfl,?_⟩
    intro e he ht hpar
    have hde : C.d < e := by omega
    change X.param π = C.afterEven at hp
    rw [hp,StarChain.afterEven, Multiset.count_add, Multiset.count_sub, Multiset.count_replicate,
      ite_eq_right (show (C.ρ,C.d) ≠ (C.ρ,e) from fun h => hde.ne (congrArg Prod.snd h)),
      Nat.sub_zero, C.single e hde ht hpar, JacquetBlocks.added]
    split
    · rw [Multiset.count_replicate,ite_eq_right (show (C.ρ,C.d-2) ≠ (C.ρ,e) from
        fun h => (show C.d-2 ≠ e by omega) (congrArg Prod.snd h)), Nat.add_zero]
    · simp
  · intro u hu hn
    have eq : u = D.E.tgt b := Classical.byContradiction fun hne =>
      hn (H.other ⟨π,hmem⟩ hp b (he.trans hq) u hu hne)
    rw [eq]
    exact h

private def path (X : JacquetSpectrum.{w,v,a} W) (C : StarChain φ p) (π : X.Rep) :
    ℕ → Option X.Rep
  | 0 => some π
  | j+1 => X.system.ascend C.ρ (C.d+2) π j

private theorem path_succ (π : X.Rep) (j : ℕ) :
    path X C π (j+1) = (path X C π j).bind (X.system.deriv C.ρ (C.d+2*(j+1))) := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [show C.d+2*(j+1+1) = C.d+2+2*(j+1) by omega]
    rfl

include H hs in
private theorem run (hφ : X.param σ = φ) (hc : C.CaseC)
    (hz : X.system.deriv C.ρ C.d σ = none) {π : X.Rep} (hπ : D.even.Tail σ π)
    (j : ℕ) (le : C.d + 2*j ≤ C.t) (τ : X.Rep) (ht : path X C π j = some τ) :
    Remainder X C j (X.code τ) ∧
    ∀ u, L (atom (X.code τ)) u ≠ 0 → ¬ Remainder X C j u →
      rise (X.jac C.ρ) C.d j (X.power C.ρ C.d σ (C.m-1)) = single u (C.m-1).factorial := by
  induction j generalizing τ with
  | zero =>
    rw [path,Option.some.injEq] at ht
    subst τ
    exact initial H hφ hc hz hπ
  | succ j ih =>
    rw [path_succ] at ht
    obtain ⟨ξ,hξ,ha⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨hr,ih'⟩ := ih (by omega) ξ hξ
    obtain ⟨hr',hj⟩ := next hs hr le ha
    refine ⟨hr',?_⟩
    intro u hu hn
    let e := C.d + 2*(j+1)
    have hd : C.d < e := by unfold e; omega
    have hp : e % 2 = C.d % 2 := by unfold e; omega
    have comm := D.commute e hd le hp
    rw [← hj,← comm] at hu
    obtain ⟨z,hz',hu'⟩ := preimage _ _ _ hu
    have hprev := ih' z hz' (fun h => hn (preserves H hs le hu' h))
    obtain ⟨⟨G,hG⟩,bound⟩ := H.higher e hd le hp
    have hzero := (bound ξ (count_one hr le)).2
    have h2 : (X.jac C.ρ e ^ 2) (L (atom (X.code ξ))) = 0 := by
      rw [sq,Module.End.mul_apply,comm,comm,← Module.End.mul_apply (X.jac C.ρ e),← sq,
        show (X.jac C.ρ e ^ 2) (atom (X.code ξ)) = 0 from hzero,map_zero]
    have exactJ := exact_step hG _ hz' hu' h2
    rw [rise,Module.End.mul_apply,hprev,← smul_single_one,map_smul]
    change (C.m-1).factorial • X.jac C.ρ e (atom z) = _
    rw [exactJ,atom,smul_single_one]

private theorem exchange {U : Type a} {N J : ℕ → Module.End ℕ (U →₀ ℕ)} {A : Equiv.Perm U}
    (d j : ℕ) (h : ∀ e, d ≤ e → e ≤ d+2*j → e % 2 = d % 2 → AubertDerivative A (N e) (J e)) :
    AubertDerivative A (rise N d j) (rise J d j) := by
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    rw [rise,rise]
    exact (ih (fun e he he' hp => h e he (by omega) hp)).comp (h _ (by omega) le_rfl (by omega))

end MixedString
open MixedString

theorem mixedStringFamily : MixedStringFamilyStatement.{w,v,a,i,o,r,g₀,r₀,g,f} := by
  intro W inst φ p X C σ L D H hs hφ hc hz π τ hπ ht u hu hn
  have hdt := C.dt
  have par := C.parity
  let s := (C.t-C.d)/2
  have le : C.d+2*s ≤ C.t := by unfold s; omega
  have he : MixedString.path X C π s = some τ := by
    unfold StarChain.ascendTail at ht
    split at ht
    · rw [show s = 0 by unfold s; omega, MixedString.path]
      exact ht
    · rw [show s = (C.t-(C.d+2))/2 + 1 by unfold s; omega, MixedString.path]
      exact ht
  have result : word X C σ = single u (C.m-1).factorial :=
    (run H hs hφ hc hz hπ s le τ he).2 u hu (fun ⟨ξ,hξ,_⟩ => hn ξ hξ)
  refine ⟨result,?_⟩
  intro N A h
  have hd : AubertDerivative A (N C.d ^ (C.m-1)) (X.jac C.ρ C.d ^ (C.m-1)) :=
    (h C.d le_rfl hdt rfl).power _
  have hall := hd.comp (exchange C.d s (fun e he he' hp => h e he (he'.trans le) hp))
  have hneg := hall.symm (atom (X.code σ))
  change aubertAction A.symm (word X C σ) = _ at hneg
  rw [result,atom,aubertAction_single,aubertAction_single] at hneg
  exact hneg.symm

end Langlands.Endoscopy.CoTempered
