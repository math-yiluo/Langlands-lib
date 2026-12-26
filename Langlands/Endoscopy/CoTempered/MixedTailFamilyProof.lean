import Langlands.Endoscopy.CoTempered.MixedTailFamily

/-! # The ascending Jacquet bound for a mixed standard module -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR MixedEndpoint Finsupp
universe w v a i o r g₀ r₀ g f
namespace MixedTail
variable {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
  {X : JacquetSpectrum.{w,v,a} W} {C : StarChain φ p} {σ : X.Rep} {L : Module.End ℕ (X.U →₀ ℕ)}

private theorem Scope.some_iff (A : Scope X) (π τ : A.spectrum.Rep) (b : W) (d : ℕ) :
    A.spectrum.system.deriv b d π = some τ ↔ X.system.deriv b d π.val = some τ.val :=
  (A.spectrum.single_eq_some_iff b d π _ τ).trans (X.single_eq_some_iff b d π.val _ τ.val).symm

private theorem Scope.none_iff (A : Scope X) (π : A.spectrum.Rep) (b : W) (d : ℕ) (hd : 2 ≤ d) :
    A.spectrum.system.deriv b d π = none ↔ X.system.deriv b d π.val = none := by
  constructor
  · intro hz
    cases h : X.system.deriv b d π.val with
    | none => rfl
    | some τ =>
      have ht := (A.some_iff π ⟨τ,A.closed _ _ _ _ π.property hd h⟩ b d).mpr h
      rw [hz] at ht
      contradiction
  · intro hz
    cases h : A.spectrum.system.deriv b d π with
    | none => rfl
    | some τ =>
      have ht := (A.some_iff π τ b d).mp h
      rw [hz] at ht
      contradiction

private theorem Scope.criterion (A : Scope X) (hs : X.system.Criterion) :
    A.spectrum.system.Criterion where
  gen_sq π := hs.gen_sq π.val
  deriv_eq_none_iff π b d hd hm := (A.none_iff π b d hd).trans (hs.deriv_eq_none_iff π.val b d hd hm)
  param_deriv π τ b d hd hm h := hs.param_deriv π.val τ.val b d hd hm ((A.some_iff π τ b d).mp h)
  gen_deriv_lowered π τ b d hd hm h :=
    hs.gen_deriv_lowered π.val τ.val b d hd hm ((A.some_iff π τ b d).mp h)
  gen_deriv_other π τ b d hd hm h :=
    hs.gen_deriv_other π.val τ.val b d hd hm ((A.some_iff π τ b d).mp h)

private theorem zero (D : FamilyData.{w,v,a,i,o,r,g₀,r₀,g,f} X C σ L) (hφ : X.param σ = φ)
    (hz : X.system.deriv C.ρ C.d σ = none) :
    (X.jac C.ρ C.d ^ C.m) (atom (X.code σ)) = 0 := by
  have h := D.top.none_iff.mp hz
  rw [hφ] at h
  exact h

private theorem initial (D : FamilyData.{w,v,a,i,o,r,g₀,r₀,g,f} X C σ L) (hφ : X.param σ = φ)
    (hc : C.CaseC) (hz : X.system.deriv C.ρ C.d σ = none) {π : X.Rep}
    (hπ : D.even.Tail σ π) :
    X.power C.ρ C.d σ (C.m-1) ≤ (C.m-1).factorial • L (atom (X.code π)) := by
  obtain ⟨_,z,_,_,h⟩ := D.P.even_single hc.2.2.2 (zero D hφ hz) D.cusp
  have hz' : X.power C.ρ C.d σ (C.m-1) z ≠ 0 := by
    rw [JacquetSpectrum.power,h,single_eq_same]
    exact Nat.factorial_ne_zero _
  obtain ⟨w,rfl⟩ := D.E.targetRank z hz'
  obtain ⟨hp,_,hmem,q,_,hq,hd⟩ := hπ
  have hw : D.E.derivative = single w.val 1 := by
    change embDomain (Function.Embedding.subtype _) (DerivativeRank.integralCoeff
      (X.jac C.ρ C.d) (C.m-1) X.code D.E.tgt σ) = _
    rw [(DerivativeRank.divided_single h).1,embDomain_single]
    rfl
  have he : w.val = q.val := single_left_injective (one_ne_zero : (1:ℤ) ≠ 0) (hw.symm.trans hd)
  have hoc := D.occurs ⟨π,hmem⟩ hp w (he.trans hq)
  rw [JacquetSpectrum.power,h]
  erw [single_le_iff,Finsupp.smul_apply,smul_eq_mul]
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hoc)

private def steps (X : JacquetSpectrum.{w,v,a} W) (C : StarChain φ p) (π : X.Rep) :
    ℕ → Option X.Rep
  | 0 => some π
  | l+1 => X.system.ascend C.ρ (C.d+2) π l

private theorem steps_succ (π : X.Rep) (l : ℕ) :
    steps X C π (l+1) = (steps X C π l).bind (X.system.deriv C.ρ (C.d+2*(l+1))) := by
  cases l with
  | zero => rfl
  | succ l =>
    rw [show C.d+2*(l+1+1) = C.d+2+2*(l+1) by omega]
    rfl

private theorem higher (C : StarChain φ p) (e : ℕ) (he : C.d < e) :
    C.afterEven.count (C.ρ,e) = φ.count (C.ρ,e) := by
  rw [StarChain.afterEven, Multiset.count_add, Multiset.count_sub, Multiset.count_replicate,
    ite_eq_right (pair_ne he.ne), Nat.sub_zero, JacquetBlocks.added]
  split
  · rw [Multiset.count_replicate, ite_eq_right (pair_ne (by omega : C.d-2 ≠ e)), Nat.add_zero]
  · simp

private theorem higher_lower (ψ : Multiset (W × ℕ)) (b : W) (k e : ℕ) (he : k < e) :
    (lowerBlocks b k ψ).count (b,e) = ψ.count (b,e) := by
  rw [lowerBlocks, Multiset.count_add]
  refine (congrArg (· + _) (@Multiset.count_filter_of_pos _ _ _ (_) _ _ ?_)).trans ?_
  · exact pair_ne he.ne'
  split
  · rw [Multiset.count_replicate, ite_eq_right (pair_ne (by omega : k-2 ≠ e)), Nat.add_zero]
  · simp

private theorem rising (D : FamilyData.{w,v,a,i,o,r,g₀,r₀,g,f} X C σ L) (hs : X.system.Criterion)
    (π : X.Rep) (hp : X.param π = C.afterEven) (l : ℕ) (hl : C.d + 2*l ≤ C.t)
    (τ : X.Rep) (ht : steps X C π l = some τ) :
    rise (X.jac C.ρ) C.d l (L (atom (X.code π))) = L (atom (X.code τ)) ∧
    ∀ e, C.d + 2*l < e → (X.param τ).count (C.ρ,e) = φ.count (C.ρ,e) := by
  induction l generalizing τ with
  | zero =>
    simp only [steps,Option.some.injEq] at ht
    subst τ
    refine ⟨rfl,fun e he => ?_⟩
    rw [hp, higher C e (by omega)]
  | succ l ih =>
    rw [steps_succ] at ht
    obtain ⟨ξ,hξ,hστ⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨hv,hcnt⟩ := ih (by omega) ξ hξ
    let k := C.d+2*(l+1)
    have hd := C.hd
    have hk : C.d < k := by unfold k; omega
    have hk' : k%2 = C.d%2 := by unfold k; omega
    have hone : (X.param ξ).count (C.ρ,k) = 1 :=
      (hcnt k (by unfold k; omega)).trans (C.single k hk hl hk')
    have hj : X.jac C.ρ k (atom (X.code ξ)) = atom (X.code τ) := by
      have h := (X.single_eq_some_iff C.ρ k ξ ((X.param ξ).count (C.ρ,k)) τ).mp hστ
      rw [JacquetSpectrum.power,hone,pow_one,Nat.factorial_one] at h
      exact h
    constructor
    · rw [rise,Module.End.mul_apply,hv,D.commute k hk hl hk',hj]
    · intro e he
      have he' : k < e := he
      have h := hs.param_deriv ξ τ C.ρ k (by omega) (Multiset.count_pos.mp (by
        change 0 < (X.param ξ).count (C.ρ,k); omega)) hστ
      change X.param τ = lowerBlocks C.ρ k (X.param ξ) at h
      rw [h,higher_lower _ _ _ _ he',hcnt e (by omega)]
end MixedTail
open MixedTail

/-- Realize the even derivative and ascend inside the standard module. -/
theorem mixedTailFamily : MixedTailFamilyStatement.{w,v,a,i,o,r,g₀,r₀,g,f} := by
  intro W inst φ p X C σ L D hs hφ
  constructor
  · intro _ hk hz
    have hz' := (D.scope.none_iff ⟨σ,D.start⟩ C.ρ C.d C.hd).mpr hz
    obtain ⟨π,hp,hg,z,hn,he,hd,_⟩ := D.E.tail hk C.hd D.cusp (D.scope.criterion hs) hz'
      (zero D hφ hz) D.pairs (by
      change C.afterEven = X.param σ - _ + _
      rw [hφ]; rfl)
    exact ⟨π.val,hp,hg,π.property,z,hn,he,hd⟩
  · intro hc hz π τ hπ ht
    have h := initial D hφ hc hz hπ
    have hsteps : steps X C π ((C.t-C.d)/2) = some τ := by
      have := C.dt
      have := C.parity
      unfold StarChain.ascendTail at ht
      split at ht
      · rw [show (C.t-C.d)/2 = 0 by omega,steps]
        exact ht
      · rw [show (C.t-C.d)/2 = (C.t-(C.d+2))/2 + 1 by omega,steps]
        exact ht
    have := C.dt
    have hr := (rising D hs π hπ.choose ((C.t-C.d)/2) (by omega) τ hsteps).1
    obtain ⟨v,hv⟩ := le_iff_exists_add.mp h
    have he := congrArg (rise (X.jac C.ρ) C.d ((C.t-C.d)/2)) hv
    rw [map_add,map_smul,hr] at he
    exact le_iff_exists_add.mpr ⟨_,he⟩

end Langlands.Endoscopy.CoTempered
