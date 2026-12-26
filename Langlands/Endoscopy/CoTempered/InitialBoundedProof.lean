import Langlands.Endoscopy.CoTempered.InitialBounded
import Langlands.Endoscopy.CoTempered.InitialFamilyLinesProof
import Langlands.Endoscopy.CoTempered.InitialIsolatedProof

/-! # Restriction along the inductions that stay within the bound -/

noncomputable section
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Packet Finsupp Multiset
open scoped Classical

universe w t v k i g r o h l p a z

namespace InitialBounded

private theorem support_step {U : Type*} {F : Module.End ℕ (U →₀ ℕ)} {q : U} {v : U →₀ ℕ}
    (h : F v q ≠ 0) : ∃ p, v p ≠ 0 ∧ F (single p 1) q ≠ 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp at h
  | add x y hx hy =>
    by_cases h₁ : F x q = 0
    · rw [_root_.map_add, Finsupp.add_apply, h₁, zero_add] at h
      obtain ⟨p,hp,ht⟩ := hy h
      exact ⟨p,by rw [Finsupp.add_apply]; omega,ht⟩
    obtain ⟨p,hp,ht⟩ := hx h₁
    exact ⟨p,by rw [Finsupp.add_apply]; omega,ht⟩
  | single p n =>
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
    exact ⟨p,by rw [single_eq_same]; exact left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

variable {W : Type w} [DecidableEq W] {X : JacquetSpectrum.{w,v,a} W} {b : W} {d : ℕ}

private theorem Within.power {A : Module.End ℕ (X.U →₀ ℕ)} {pair : Multiset (W × ℕ)}
    {weight : Multiset (W × ℕ) →+ ℕ} {cap : ℕ} (H : Within X A pair weight cap)
    (s : X.Rep) (n : ℕ) (bound : weight (X.param s + n • pair) ≤ cap) :
    PairRestriction X.system X.code s (A ^ n) (n • pair) := by
  induction n with
  | zero =>
    intro q h
    simp only [pow_zero, Module.End.one_apply] at h
    have hq : q = X.code s := by by_contra hn; exact h (single_eq_of_ne hn)
    exact ⟨s,hq.symm,by simp,by simp⟩
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc, _root_.map_add] at bound
    intro q h
    rw [pow_succ', Module.End.mul_apply] at h
    obtain ⟨p,hp,hq⟩ := support_step h
    obtain ⟨t,rfl,h₁,g₁⟩ := ih (by omega) p hp
    change X.param t = X.param s + n • pair at h₁
    obtain ⟨r,hr,h₂,g₂⟩ := H t (by rw [h₁,_root_.map_add]; exact bound) q hq
    change X.param r = X.param t + pair at h₂
    refine ⟨r,hr,?_,fun c d hd => ?_⟩
    · change X.param r = X.param s + (n+1) • pair
      rw [h₂,h₁,add_assoc,succ_nsmul]
    · refine (g₂ _ _ ?_).trans (g₁ _ _ hd)
      change (c,d) ∈ X.param t
      rw [h₁]
      exact subset_add_left hd

namespace Segment
variable (Y : Segment X b d) (sep : ∀ φ, SeparatesAt X.system φ)

omit [DecidableEq W] in
private theorem copies (z : W × ℕ) (l : ℕ) :
    l • replicate 2 z = replicate (2*l) z := by
  induction l with
  | zero => simp
  | succ l ih => rw [succ_nsmul,ih,Nat.mul_succ,replicate_add]

private theorem restrictions (s : X.Rep) (l : ℕ)
    (h : Y.weight (X.param s + l • replicate 2 (b,d)) ≤ Y.cap) :
    PairRestriction X.system X.code s (Y.A ^ l) (replicate (2*l) (b,d)) ∧
    PairRestriction X.system X.code s (Y.B ^ l) (JacquetBlocks.added b d (2*l)) := by
  have small : Y.weight (X.param s + l • JacquetBlocks.added b d 2) ≤ Y.cap := by
    rw [_root_.map_add, _root_.map_nsmul, smul_eq_mul] at h ⊢
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ Y.shrink) _).trans h
  have he : l • JacquetBlocks.added b d 2 = JacquetBlocks.added b d (2*l) := by
    unfold JacquetBlocks.added
    split
    · exact copies _ _
    · exact smul_zero _
  rw [← copies, ← he]
  exact ⟨Y.source.power s l h, Y.shortened.power s l small⟩

include Y sep in
private theorem peel (σ : X.Rep) (n l : ℕ) (hc : (X.param σ).count (b,d) = n + 2*l + 1) :
    ∃ s, (X.param s).count (b,d) = n + 1 ∧
      X.param σ = X.param s + l • replicate 2 (b,d) ∧
      (Y.A ^ l) (single (X.code s) 1) = single (X.code σ) 1 := by
  induction l generalizing σ with
  | zero => exact ⟨σ,by simpa using hc,by simp,by simp⟩
  | succ l ih =>
    obtain ⟨r,room,hr⟩ := Y.remove σ (by omega)
    have H := Y.source r room
    have hp : X.param σ = X.param r + replicate 2 (b,d) := (H.member hr).1
    have hcnt := hc
    rw [hp,count_add,count_replicate_self] at hcnt
    have hm : (b,d) ∈ X.param r := count_pos.mp (by omega)
    have sub : replicate 2 (b,d) ⊆ X.system.param r := by
      intro x hx
      rw [eq_of_mem_replicate hx]
      exact hm
    have hn : Y.A (single (X.code r) 1) ≠ 0 := by
      intro hz
      have he := single_le_iff.mp hr
      simp [hz] at he
    obtain ⟨t,ht,_⟩ := H.irreducible sub (sep _) (Y.simple r room) hn
    change Y.A (single (X.code r) 1) = single (X.code t) 1 at ht
    have htσ : X.code t = X.code σ := by
      by_contra he
      have hl := single_le_iff.mp hr
      rw [ht,single_eq_of_ne' he] at hl
      exact Nat.not_succ_le_zero 0 hl
    obtain ⟨s,hs,hp',he⟩ := ih r (by omega)
    refine ⟨s,hs,by rw [hp,hp',add_assoc,succ_nsmul],?_⟩
    rw [pow_succ',Module.End.mul_apply,he]
    exact ht.trans (congrArg (fun v => single v 1) htσ)

/-- Package the same centered segment operators with the result of the repeated extraction. -/
private def previous {σ s : X.Rep} {n l : ℕ} (hc : (X.param σ).count (b,d) = n + 2*l + 1)
    (hi : (Y.A ^ l) (single (X.code s) 1) = single (X.code σ) 1)
    (he : n = 0 ∨ n = 1 ∧ X.jac b d (single (X.code s) 1) ≠ 0) :
    PreviousDerivative (X.jac b d) (X.code σ) ((X.param σ).count (b,d)) where
  A := Y.A
  L := Y.L
  R := Y.R
  B := Y.B
  pair := Y.pair
  faithful := Y.faithful
  l := l
  n := n
  size := hc
  r := X.code s
  induced := hi
  base := he

include Y sep in
private theorem even (σ : X.Rep) (hk : 2 ≤ (X.param σ).count (b,d))
    (he : Even ((X.param σ).count (b,d))) :
    Nonempty (PreviousDerivative (X.jac b d) (X.code σ) ((X.param σ).count (b,d))) := by
  obtain ⟨j,hj⟩ := he
  let l := j - 1
  have hc : (X.param σ).count (b,d) = 1 + 2*l + 1 := by omega
  obtain ⟨s,hs,_,hi⟩ := Y.peel sep σ 1 l hc
  exact ⟨Y.previous hc hi (Or.inr ⟨rfl,Y.first s hs⟩)⟩

end Segment

private theorem Unitary.line {I : Module.End ℕ (X.U →₀ ℕ)} (D : Unitary X b I)
    (sep : ∀ φ, SeparatesAt X.system φ) :
    UnitaryLine X.system X.code (X.jac b 1) D.A (replicate 2 (b,1)) 2 := by
  refine ⟨D.rule,by decide,D.reduced,?_,?_⟩
  · intro σ hσ
    obtain ⟨t,ht,hf⟩ := D.remove σ hσ
    have hn : I (single (X.code t) 1) ≠ 0 := by
      intro hz
      have hl := single_le_iff.mp ht
      simp [hz] at hl
    have he := D.agree t (.inl hn)
    refine ⟨t,he.symm ▸ ht,hf,?_⟩
    intro u hu
    exact D.pair.restrict t u (fun hz => hu ((DFunLike.congr_fun he u).trans hz))
  · intro t σ hp hi
    have he := D.agree t (.inr ⟨σ,hi⟩)
    exact he.trans ((D.pair.restrict t).repeated (sep _) (D.pair.simple t) hp (hi.trans_eq he))

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} (T : JacquetTable B W) (σ : TableOcc B)

private theorem forget {s : (T.familySpectrum σ).Rep} {A : Module.End ℕ (TableIrr B →₀ ℕ)}
    {φ : Multiset (W × ℕ)}
    (h : PairRestriction (T.familySpectrum σ).system (T.familySpectrum σ).code s A φ) :
    PairRestriction T.system T.spectrum.code s.val A φ := by
  intro u hu
  obtain ⟨z,hz,hp,hg⟩ := h u hu
  exact ⟨z.val,hz,hp,hg⟩

private theorem familyOdd (hT : T.system.Criterion) (b : W) (d : ℕ)
    (Y : Segment (T.familySpectrum σ) b d)
    (sep : ∀ φ, SeparatesAt (T.familySpectrum σ).system φ)
    (hd : 2 ≤ d) (hk : Odd ((T.spectrum.param σ).count (b,d)))
    (hz : T.spectrum.power b d σ ((T.spectrum.param σ).count (b,d)) = 0) :
    Nonempty (T.spectrum.OddPrevious σ b d) := by
  obtain ⟨l,hl⟩ := hk
  have hc : (T.spectrum.param σ).count (b,d) = 0 + 2*l + 1 := by omega
  obtain ⟨s,_,hp,hi⟩ := Y.peel sep (T.selfInFamily σ) 0 l hc
  let D := Y.previous (σ := T.selfInFamily σ) (s := s) (l := l) (n := 0) hc hi (Or.inl rfl)
  obtain ⟨G,hG⟩ := Y.cuspidal
  have hh : (T.spectrum.param σ).count (b,d) - 1 = 2*l := by omega
  obtain ⟨ha,hb⟩ := Y.restrictions s l (by rw [← hp]; exact Y.bound _)
  refine T.spectrum.oddPrevious_of_restrict hT (r := s.val) hd ⟨l,hl⟩ hz D hG rfl ?_ ?_
  · rw [hh]
    exact forget T σ ha
  · rw [hh]
    exact forget T σ hb

private theorem contains_pair {W : Type w} {φ : Multiset (W × ℕ)} {b : W}
    (hc : 2 ≤ φ.count (b,1)) : (b,1) ∈ φ ∧ replicate 2 (b,1) ≤ φ :=
  ⟨Multiset.count_pos.mp (by omega),Multiset.le_count_iff_replicate_le.mp hc⟩

end InitialBounded

open InitialBounded

theorem initialBounded : InitialBoundedStatement.{w,t,v,k,i,g,r,o,h,l,p} := by
  intro V _ _ K B W _ T sep
  constructor
  · intro H
    constructor
    · intro σ b d hd hk hz
      have hm : (b,d) ∈ T.spectrum.param σ := by
        obtain ⟨l,hl⟩ := hk
        exact count_pos.mp (by omega)
      exact familyOdd T σ T.fullCriterion b d (H σ b d hd hm).some (sep σ) hd hk hz
    · intro σ b d hd hm hk he _
      exact (H σ b d hd hm).some.even (sep σ) (T.selfInFamily σ) hk he
  intro b I line packet
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro σ u hu
    have hn : I (single σ.code 1) ≠ 0 := fun e => hu (DFunLike.congr_fun e u)
    obtain ⟨D⟩ := line σ (.inr hn)
    obtain ⟨s,hs,hp,hg⟩ := D.pair.restrict (T.selfInFamily σ) u hu
    exact ⟨s.val,hs,hp,hg⟩
  · intro σ u
    by_cases hn : I (single σ.code 1) = 0
    · change I (single σ.code 1) u ≤ 1
      rw [hn]
      exact Nat.zero_le _
    obtain ⟨D⟩ := line σ (.inr hn)
    exact D.pair.simple (T.selfInFamily σ) u
  · intro σ hr hb ho
    obtain ⟨D⟩ := line σ (.inl hb)
    have L := D.line (sep σ)
    obtain ⟨s,n,hp,hg,hn,hJ,hz⟩ := InitialZero.of_unitaryLine
      (S := (T.familySpectrum σ).system) L (T.selfInFamily σ) (T.reducedInFamily σ hr) hb ho
    exact ⟨s.val,n,hp,hg,hn,hJ,hz⟩
  · intro σ hσ
    obtain ⟨hm,hp⟩ := contains_pair hσ
    obtain ⟨D⟩ := line σ (.inl hm)
    obtain ⟨s,hs,_⟩ := D.remove (T.selfInFamily σ) hp
    exact ⟨s.val,hs⟩
  · intro t ht hb σ hi
    have hi' : I (single t.code 1) σ.code ≠ 0 := Nat.ne_of_gt (single_le_iff.mp hi)
    have hn : I (single t.code 1) ≠ 0 := fun e => hi' (by rw [e]; rfl)
    obtain ⟨D,s,hs,⟨P⟩⟩ := packet t ht hb hn
    have hst : s.val.code = t.code := congrArg TableOcc.code hs
    have ha : D.A (single s.val.code 1) = I (single t.code 1) := by
      rw [← hst]
      exact D.agree s (.inl (by change I (single s.val.code 1) ≠ 0; rwa [hst]))
    have hm : (b,1) ∉ (T.familySpectrum t).system.param s := by
      change (b,1) ∉ s.val.param T.L
      rw [hs]
      exact hb 1
    have L := D.line (sep t)
    obtain ⟨⟨x,y,he,hg,hx,hy⟩,hJ⟩ := initialIsolated _ _ _ _ _ s hm L P
    change single s.val.code 1 ≤ T.jac b 1 (single x.val.code 1) at hx
    change single s.val.code 1 ≤ T.jac b 1 (single y.val.code 1) at hy
    rw [hst] at hx hy
    refine ⟨⟨x.val,y.val,ha.symm.trans he,hg,hx,hy⟩,?_⟩
    have hn' : D.A (single s.val.code 1) σ.code ≠ 0 :=
      fun h => hi' ((DFunLike.congr_fun ha σ.code).symm.trans h)
    obtain ⟨z,hz,_,_⟩ := D.pair.restrict s σ.code
      (by change I (single s.val.code 1) σ.code ≠ 0; rwa [hst])
    change z.val.code = σ.code at hz
    have hmz : single z.val.code 1 ≤ D.A (single s.val.code 1) := by
      rw [hz]
      exact single_le_iff.mpr (Nat.pos_of_ne_zero hn')
    have hout : T.jac b 1 (single z.val.code 1) = single s.val.code 1 := hJ z hmz
    rw [hz,hst] at hout
    exact hout

end Langlands.Endoscopy.CoTempered
