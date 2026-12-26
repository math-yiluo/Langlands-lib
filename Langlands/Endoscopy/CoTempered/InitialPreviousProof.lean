import Langlands.Endoscopy.CoTempered.InitialPrevious

/-! # Construction of the two preceding derivative comparisons -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Finsupp Multiset
open scoped Classical
universe w v a t k i g r o

namespace SinglePair
variable {W : Type w} {U : Type a} {S : DerivativeSystem.{w,v} W} {j : S.Rep ↪ U}
    {A : Module.End ℕ (U →₀ ℕ)} {extra : Multiset (W × ℕ)} (H : SinglePair S j A extra)
    (sep : ∀ φ, SeparatesAt S φ)

private theorem apply_sum (F : Module.End ℕ (U →₀ ℕ)) (x : U →₀ ℕ) (u : U) :
    F x u = ∑ z ∈ x.support, x z * F (single z 1) u := by
  have he : x = ∑ z ∈ x.support, x z • single z (1 : ℕ) := by
    simpa only [Finsupp.sum,smul_single,smul_eq_mul,mul_one] using (Finsupp.sum_single x).symm
  conv_lhs => rw [he]
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]

include H sep in
theorem compose {r : S.Rep} {C : Module.End ℕ (U →₀ ℕ)} {φ : Multiset (W × ℕ)}
    (R : PairRestriction S j r C φ) (hs : ∀ u, C (single (j r) 1) u ≤ 1) :
    PairRestriction S j r (A*C) (φ + extra) ∧ ∀ u, (A*C) (single (j r) 1) u ≤ 1 := by
  let x := C (single (j r) 1)
  have step (u : U) (hu : A x u ≠ 0) : A x u ≤ 1 ∧
      ∃ t, j t = u ∧ S.param t = S.param r + (φ + extra) ∧
      ∀ b d, (b,d) ∈ S.param r → S.gen t b d = S.gen r b d := by
    rw [apply_sum] at hu ⊢
    obtain ⟨z,hz,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    obtain ⟨s,hsz,hp,hg⟩ := R z (Finsupp.mem_support_iff.mp hz)
    subst z
    obtain ⟨t,ht,hpt,hgt⟩ := H.restrict s u (right_ne_zero_of_mul h)
    subst u
    refine ⟨?_, t,rfl,by rw [hpt,hp,add_assoc],?_⟩
    · rw [Finset.sum_eq_single_of_mem _ hz]
      · exact (Nat.mul_le_mul (hs _) (H.simple s _)).trans (by decide)
      · intro y hy hne
        obtain ⟨s',rfl,hp',_⟩ := R y (Finsupp.mem_support_iff.mp hy)
        by_contra hterm
        obtain ⟨t',ht',_,hgt'⟩ := H.restrict s' (j t) (right_ne_zero_of_mul hterm)
        obtain rfl := j.injective ht'
        apply hne
        congr 1
        exact sep _ s' s hp' hp (fun b d hb => (hgt' b d (hp'.symm ▸ hb)).symm.trans
          (hgt b d (hp.symm ▸ hb)))
    · intro b d hb
      exact (hgt b d (by rw [hp]; exact subset_add_left hb)).trans (hg b d hb)
  refine ⟨fun u hu => (step u hu).2,fun u => ?_⟩
  change A x u ≤ 1
  by_cases hu : A x u = 0
  · simp [hu]
  exact (step u hu).1

include H sep in
theorem power (r : S.Rep) (n : ℕ) :
    PairRestriction S j r (A ^ n) (n • extra) ∧ ∀ u, (A ^ n) (single (j r) 1) u ≤ 1 := by
  induction n with
  | zero =>
    rw [pow_zero,zero_smul]
    constructor
    · intro u hu
      by_cases h : j r = u
      · exact ⟨r,h,by simp,fun _ _ _ => rfl⟩
      · simp [h] at hu
    · intro u
      simp [Finsupp.single_apply]
      split <;> decide
  | succ n ih =>
    rw [pow_succ',succ_nsmul]
    exact compose H sep ih.1 ih.2
end SinglePair

namespace SegmentPairLine
variable {W : Type w} [DecidableEq W] {X : JacquetSpectrum.{w,v,a} W} {b : W} {d : ℕ}
    (Y : SegmentPairLine X b d) (sep : ∀ φ, SeparatesAt X.system φ)

omit [DecidableEq W] in
private theorem copies (z : W × ℕ) (l : ℕ) :
    l • replicate 2 z = replicate (2*l) z := by
  induction l with
  | zero => simp
  | succ l ih => rw [succ_nsmul,ih,Nat.mul_succ,replicate_add]

include sep in
theorem full (σ : X.Rep) (l : ℕ) : PairRestriction X.system X.code σ (Y.A ^ l)
    (replicate (2*l) (b,d)) := by
  rw [← copies]
  exact (SinglePair.power Y.source sep σ l).1

include sep in
theorem short (σ : X.Rep) (l : ℕ) : PairRestriction X.system X.code σ (Y.B ^ l)
    (JacquetBlocks.added b d (2*l)) ∧ ∀ u, (Y.B ^ l) (single (X.code σ) 1) u ≤ 1 := by
  have h := SinglePair.power Y.shortened sep σ l
  have he : l • JacquetBlocks.added b d 2 = JacquetBlocks.added b d (2*l) := by
    unfold JacquetBlocks.added
    split
    · exact copies _ _
    · exact smul_zero _
  rw [he] at h
  exact ⟨h.1,h.2⟩

include sep in
theorem peel (σ : X.Rep) (n l : ℕ) (hc : (X.param σ).count (b,d) = n + 2*l + 1) :
    ∃ s, (X.param s).count (b,d) = n + 1 ∧
      (Y.A ^ l) (single (X.code s) 1) = single (X.code σ) 1 := by
  induction l generalizing σ with
  | zero => exact ⟨σ,by simpa using hc,by simp⟩
  | succ l ih =>
    obtain ⟨r,hr⟩ := Y.remove σ (by omega)
    have H := Y.source.restrict r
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
    obtain ⟨t,ht,_⟩ := H.irreducible sub (sep _) (Y.source.simple r) hn
    change Y.A (single (X.code r) 1) = single (X.code t) 1 at ht
    have htσ : X.code t = X.code σ := by
      by_contra he
      have hl := single_le_iff.mp hr
      rw [ht,single_eq_of_ne' he] at hl
      exact Nat.not_succ_le_zero 0 hl
    obtain ⟨s,hs,he⟩ := ih r (by omega)
    refine ⟨s,hs,?_⟩
    rw [pow_succ',Module.End.mul_apply,he]
    exact ht.trans (congrArg (fun v => single v 1) htσ)

/-- Package the same centered segment operators with the result of the repeated extraction. -/
def previous {σ s : X.Rep} {n l : ℕ} (hc : (X.param σ).count (b,d) = n + 2*l + 1)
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
theorem odd (hX : X.system.Criterion) (hd : 2 ≤ d) (σ : X.Rep)
    (hk : Odd ((X.param σ).count (b,d))) (hz : X.power b d σ ((X.param σ).count (b,d)) = 0) :
    Nonempty (X.OddPrevious σ b d) := by
  obtain ⟨l,hl⟩ := hk
  have hc : (X.param σ).count (b,d) = 0 + 2*l + 1 := by omega
  obtain ⟨s,_,hi⟩ := Y.peel sep σ 0 l hc
  let D := Y.previous hc hi (Or.inl rfl)
  obtain ⟨G,hG⟩ := Y.cuspidal
  have hh : (X.param σ).count (b,d) - 1 = 2*l := by omega
  refine X.oddPrevious_of_restrict hX (r := s) hd ⟨l,hl⟩ hz D hG rfl ?_ ?_
  · rw [hh]; exact Y.full sep s l
  · rw [hh]; exact (Y.short sep s l).1

include Y sep in
theorem even (σ : X.Rep) (hk : 2 ≤ (X.param σ).count (b,d)) (he : Even ((X.param σ).count (b,d))) :
    ∃ (D : PreviousDerivative (X.jac b d) (X.code σ) ((X.param σ).count (b,d))) (s r : X.Rep),
      EvenRestriction X.system X.code (σ := σ) D s r b d := by
  obtain ⟨j,hj⟩ := he
  let l := j - 1
  have hc : (X.param σ).count (b,d) = 1 + 2*l + 1 := by omega
  obtain ⟨s,hs,hi⟩ := Y.peel sep σ 1 l hc
  let D := Y.previous hc hi (Or.inr ⟨rfl,Y.first s hs⟩)
  obtain ⟨r,hr⟩ := Y.remove s (by omega)
  have hh : (X.param σ).count (b,d) - 2 = 2*l := by omega
  obtain ⟨hshort,hsimple⟩ := Y.short sep r l
  refine ⟨D,s,r,rfl,hr,Y.source.restrict r,Y.full sep s l,?_,hsimple,sep _⟩
  rw [hh]
  exact hshort
end SegmentPairLine

theorem initialPrevious : InitialPreviousStatement.{w,v,t,k,i,g,r,o} := by
  intro V _ _ K B W _ T hX sep H
  have even (σ : T.spectrum.Rep) b d (hd : 2 ≤ d) (hk : 2 ≤ (T.spectrum.param σ).count (b,d))
      (he : Even ((T.spectrum.param σ).count (b,d))) :=
    (H b d hd ⟨σ,count_pos.mp (by omega)⟩).some.even sep σ hk he
  refine ⟨?_,?_,even⟩
  · intro σ b d hd hk hz
    have hmem : (b,d) ∈ T.spectrum.param σ := by
      obtain ⟨l,hl⟩ := hk
      exact count_pos.mp (by omega)
    exact (H b d hd ⟨σ,hmem⟩).some.odd sep hX hd σ hk hz
  · intro σ b d hd _ hk he _
    exact ⟨(even σ b d hd hk he).choose⟩
end Langlands.Endoscopy.CoTempered
