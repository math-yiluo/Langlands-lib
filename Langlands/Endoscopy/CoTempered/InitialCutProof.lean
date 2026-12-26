import Langlands.Endoscopy.CoTempered.InitialCut

/-! # Restriction of the unitary comparison to the bounded degrees -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Packet Finsupp Multiset
open scoped Classical

universe a w t v k i g r o h j p

namespace InitialCut
variable {U : Type a} (D : Data U)

theorem column (x : U) : retained D (single x 1) =
    if D.eligible x ∧ D.degree x + D.step ≤ D.cap then D.A (single x 1) else 0 := by
  rw [retained,linearCombination_single,one_smul]

private theorem active {x : U} (hn : retained D (single x 1) ≠ 0) :
    D.eligible x ∧ D.degree x + D.step ≤ D.cap := by
  by_contra hc
  exact hn ((column D x).trans (ite_eq_right hc))

theorem power (k : ℕ) (x : U) (hx : D.eligible x) (hk : D.degree x + k * D.step ≤ D.cap) :
    (retained D ^ k) (single x 1) = (D.A ^ k) (single x 1) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    have fit : D.degree x + D.step ≤ D.cap := by omega
    rw [pow_succ,pow_succ D.A,Module.End.mul_apply,Module.End.mul_apply,
      column,ite_eq_left ⟨hx,fit⟩,← sum_single (D.A (single x 1)),map_finsuppSum,map_finsuppSum]
    apply Finsupp.sum_congr
    intro y hy
    obtain ⟨he,hd⟩ := D.raises x y hx (mem_support_iff.mp hy)
    have h : D.degree y + k * D.step ≤ D.cap := by omega
    rw [← smul_single_one,map_smul,map_smul,ih y he h]

theorem commute (a : Equiv.Perm U) (he : ∀ x, D.eligible (a x) ↔ D.eligible x)
    (hd : ∀ x, D.degree (a x) = D.degree x) (ha : AubertDerivative a D.A D.A) :
    AubertDerivative a (retained D) (retained D) := by
  apply AubertDerivative.of_multiplicity
  intro x y
  rw [column,column,he,hd]
  split
  · rw [← aubertAction_apply a _ y, ha,aubertAction_single]
  · rfl

variable {W : Type w} [DecidableEq W] {X : JacquetSpectrum.{w,v,a} W}
    {b : W} {M : Data X.U}

private theorem Full.fits (H : Full X b M) (s t : X.Rep)
    (hi : single (X.code t) 1 ≤ M.A (single (X.code s) 1)) :
    M.degree (X.code s) + M.step ≤ M.cap := by
  have hn : M.A (single (X.code s) 1) (X.code t) ≠ 0 :=
    Nat.ne_of_gt (single_le_iff.mp hi)
  rw [← (M.raises _ _ (H.eligible s) hn).2]
  exact H.bound t

/-- The unchanged full operator supplies the unitary derivative relation. -/
def Full.unitary (H : Full X b M) : InitialBounded.Unitary X b (retained M) where
  A := M.A
  rule := H.rule
  pair := by
    constructor
    · intro t u hu
      rw [column] at hu
      split at hu
      · rename_i h
        exact H.restrict t h.2 u hu
      · exact False.elim (hu rfl)
    · intro t u
      rw [column]
      split
      · rename_i h
        exact H.simple t h.2 u
      · exact Nat.zero_le _
  agree := by
    intro t ht
    have hf : M.degree (X.code t) + M.step ≤ M.cap := by
      rcases ht with h | ⟨s,hs⟩
      · exact (active M h).2
      · exact H.fits t s hs
    rw [column,ite_eq_left ⟨H.eligible t,hf⟩]
  reduced := H.reduced
  remove := by
    intro t ht
    obtain ⟨s,hi,hf⟩ := H.remove t ht
    refine ⟨s,?_,hf⟩
    rw [column,ite_eq_left ⟨H.eligible s,H.fits s t hi⟩]
    exact hi

end InitialCut

open InitialCut

theorem initialCut : InitialCutStatement.{a,w,t,v,k,i,g,r,o,h,j,p} := by
  refine ⟨fun D => ⟨power D,commute D⟩,fun X b D H => ⟨H.unitary,rfl⟩,?_⟩
  intro V _ _ K B W _ T D b H
  constructor
  · intro x hx
    have he : (D b).eligible x.code := by
      rcases hx with h | h
      · exact H.present x h
      · exact (active (D b) h).1
    exact ⟨(H.family x he).unitary⟩
  · intro x hd hb hn
    obtain ⟨he,hf⟩ := active (D b) hn
    exact ⟨(H.family x he).unitary,point T x,rfl,H.packet x hd hb he hf⟩

end Langlands.Endoscopy.CoTempered
