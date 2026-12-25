import Langlands.Endoscopy.CoTempered.StarOddRestriction

/-! # Simultaneous induction on pairs in the odd predecessor -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Packet Finsupp Multiset
open scoped Classical
universe u g r i o w t v k a

namespace StarOddRestriction
variable {W : Type w} [DecidableEq W] {X : JacquetSpectrum.{w,v,a} W}
    {b : W} {d : ℕ}

/-- Extend a restriction by one step, requiring room only at the resulting parameter. -/
private theorem extend {A : Module.End ℕ (X.U →₀ ℕ)} {s : X.Rep} {l : ℕ}
    {φ ψ : Multiset (W × ℕ)} {weight : Multiset (W × ℕ) →+ ℕ} {cap : ℕ}
    (prior : PairRestriction X.system X.code s (A ^ l) φ)
    (step : InitialBounded.Within X A ψ weight cap) (room : weight (X.param s + φ + ψ) ≤ cap) :
    PairRestriction X.system X.code s (A ^ (l+1)) (φ + ψ) := by
  intro q hq
  rw [pow_succ',Module.End.mul_apply] at hq
  let v := (A ^ l) (single (X.code s) 1)
  change A v q ≠ 0 at hq
  rw [← Finsupp.sum_single v,Finsupp.sum,map_sum,Finsupp.finsetSum_apply] at hq
  obtain ⟨p,hp,hstep⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  obtain ⟨x,rfl,hx,gx⟩ := prior p (mem_support_iff.mp hp)
  change X.param x = X.param s + φ at hx
  have ne : A (single (X.code x) 1) q ≠ 0 := by
    intro eq
    apply hstep
    change A (single (X.code x) (v (X.code x))) q = 0
    rw [← Finsupp.smul_single_one,map_smul,Finsupp.smul_apply,eq,smul_zero]
  obtain ⟨y,hy,he,gy⟩ := step x (by rw [hx]; exact room) q ne
  change X.param y = X.param x + ψ at he
  refine ⟨y,hy,?_,fun c n hn => (gy c n ?_).trans (gx c n hn)⟩
  · change X.param y = X.param s + (φ + ψ)
    rw [he,hx,add_assoc]
  · change (c,n) ∈ X.param x
    rw [hx]
    exact subset_add_left hn

private theorem peel (Y : InitialBounded.Segment X b d)
    (sep : ∀ φ, SeparatesAt X.system φ) (l : ℕ) (σ : X.Rep)
    (hc : (X.param σ).count (b,d) = 2*l+1) :
    ∃ s, (Y.A ^ l) (single (X.code s) 1) = single (X.code σ) 1 ∧
      X.param σ = X.param s + l • replicate 2 (b,d) ∧
      Y.weight (X.param s + l • JacquetBlocks.added b d 2) ≤ Y.weight (X.param σ) ∧
      PairRestriction X.system X.code s (Y.A ^ l) (l • replicate 2 (b,d)) ∧
      PairRestriction X.system X.code s (Y.B ^ l) (l • JacquetBlocks.added b d 2) := by
  induction l generalizing σ with
  | zero =>
    refine ⟨σ,by simp,by simp,by simp,?_,?_⟩ <;>
      intro q hq <;> simp only [pow_zero,Module.End.one_apply] at hq
    all_goals
      have eq : q = X.code σ := by by_contra h; exact hq (single_eq_of_ne h)
      exact ⟨σ,eq.symm,by simp,by simp⟩
  | succ l ih =>
    obtain ⟨r,room,hr⟩ := Y.remove σ (by omega)
    have src := Y.source r room
    have hσ : X.param σ = X.param r + replicate 2 (b,d) := (src.member hr).1
    rw [hσ,count_add,count_replicate_self] at hc
    have cr : (X.param r).count (b,d) = 2*l+1 := by omega
    have contained : replicate 2 (b,d) ⊆ X.system.param r := by
      intro z hz
      rw [eq_of_mem_replicate hz]
      exact count_pos.mp (show 0 < (X.param r).count (b,d) by omega)
    have pos := single_le_iff.mp hr
    have ne : Y.A (single (X.code r) 1) ≠ 0 := by
      intro hz
      simp [hz] at pos
    obtain ⟨t,ht,_⟩ := src.irreducible contained (sep _) (Y.simple r room) ne
    change Y.A (single (X.code r) 1) = single (X.code t) 1 at ht
    have eq : X.code σ = X.code t := by
      by_contra hne
      rw [ht,single_eq_of_ne hne] at pos
      exact Nat.not_succ_le_zero 0 pos
    obtain ⟨s,hs,hp,small,ha,hb⟩ := ih r cr
    have wt : Y.weight (X.param s + l • JacquetBlocks.added b d 2 + JacquetBlocks.added b d 2) ≤
        Y.weight (X.param σ) := by
      rw [hσ,_root_.map_add Y.weight (X.param r),_root_.map_add]
      exact Nat.add_le_add small Y.shrink
    refine ⟨s,?_,?_,?_,?_,?_⟩
    · rw [pow_succ',Module.End.mul_apply,hs,ht,eq]
    · rw [hσ,hp,succ_nsmul,add_assoc]
    · rw [succ_nsmul,← add_assoc]
      exact wt
    · rw [succ_nsmul]
      exact extend ha Y.source (by rw [← hp]; exact room)
    · rw [succ_nsmul]
      exact extend hb Y.shortened (wt.trans (Y.bound σ))

omit [DecidableEq W] in
private theorem copies (l : ℕ) (z : W × ℕ) : l • replicate 2 z = replicate (2*l) z := by
  induction l with
  | zero => simp
  | succ l ih => rw [succ_nsmul,ih,Nat.mul_succ,replicate_add]

private theorem family {V : Type t} [Group V] [TopologicalSpace V] {G H J : Index (Quadratic V)}
    (h : G.SameFamily H) (h' : G.SameFamily J) : H.SameFamily J := by
  cases G <;> cases H <;> cases J <;> simp_all [Index.SameFamily]

end StarOddRestriction

open StarOddRestriction

set_option maxHeartbeats 1500000 in
theorem starOddRestriction : StarOddRestrictionStatement.{u,g,r,i,o,w,t,v,k} := by
  intro separation V _ _ K B W _ L F base basis cat presents pairing coords jac code X lines σ b d hd odd hz
  let Y := starFamilySpectrum L code jac σ
  obtain ⟨J⟩ := lines σ b d hd odd hz
  have sep : ∀ φ, SeparatesAt Y.system φ := by
    intro φ x y hx hy agree
    obtain ⟨e,⟨a⟩⟩ := coords x.val
    obtain ⟨e',⟨a'⟩⟩ := coords y.val
    have matchKey := separation L x.val y.val cat (presents _) (presents _) a a'
      (family x.property.1 y.property.1) (hx.trans hy.symm)
    apply Subtype.ext
    refine matchKey.2 (pairing _) ?_
    intro c n hn
    exact agree c n ((show x.val.param L = φ from hx) ▸ hn)
  let start : Y.Rep := ⟨σ,by cases σ.key.G <;> simp [Index.SameFamily],rfl⟩
  obtain ⟨l,hl⟩ := odd
  have hc : (X.param σ).count (b,d) = 2*l+1 := by omega
  obtain ⟨s,hs,_,_,ha,hb⟩ := peel (X := Y) J sep l start hc
  let D : PreviousDerivative (X.jac b d) (X.code σ) ((X.param σ).count (b,d)) :=
    { A := J.A
      L := J.L
      R := J.R
      B := J.B
      pair := J.pair
      faithful := J.faithful
      l := l
      n := 0
      size := by omega
      r := Y.code s
      induced := hs
      base := Or.inl rfl }
  have forget {A : Module.End ℕ (X.U →₀ ℕ)} {φ : Multiset (W × ℕ)}
      (h : PairRestriction Y.system Y.code s A φ) :
      PairRestriction X.system X.code s.val A φ := by
    intro q hq
    obtain ⟨x,hx,hp,hg⟩ := h q hq
    exact ⟨x.val,hx,hp,hg⟩
  obtain ⟨G,hG⟩ := J.cuspidal
  have eq : (X.param σ).count (b,d) - 1 = 2*l := by omega
  refine ⟨s.val,G,D,hG,rfl,?_,?_⟩
  · rw [eq,← copies]
    exact forget ha
  · have add : JacquetBlocks.added b d (2*l) = l • JacquetBlocks.added b d 2 := by
      unfold JacquetBlocks.added
      split
      · exact (copies l _).symm
      · simp
    rw [eq,add]
    exact forget hb

end Langlands.Endoscopy.CoTempered
