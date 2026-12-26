import Langlands.Endoscopy.CoTempered.InitialSupported
import Langlands.Endoscopy.CoTempered.InitialFamilyLinesProof
import Langlands.Endoscopy.CoTempered.InitialIsolatedProof

/-! # Combining supported unitary lines on a Jacquet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Finsupp Multiset
open scoped Classical

universe w t v k i g r o h l p

private theorem contains_pair {W : Type w} {φ : Multiset (W × ℕ)} {b : W}
    (hc : 2 ≤ φ.count (b,1)) : (b,1) ∈ φ ∧ replicate 2 (b,1) ≤ φ :=
  ⟨Multiset.count_pos.mp (by omega),Multiset.le_count_iff_replicate_le.mp hc⟩

set_option maxHeartbeats 900000 in
/-- The global operator is only compared with a family induction where the
label is present or the global induction contributes. -/
theorem initialSupported : InitialSupportedStatement.{w,t,v,k,i,g,r,o,h,l,p} := by
  intro V _ _ K B W _ T b I sep line packet
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro σ u hu
    have hn : I (single σ.code 1) ≠ 0 := fun e => hu (DFunLike.congr_fun e u)
    obtain ⟨D⟩ := line σ (.inr hn)
    have ha : D.step.I (single σ.code 1) = I (single σ.code 1) := D.agree (T.selfInFamily σ)
    obtain ⟨s,hs,hp,hg⟩ := D.step.pair.restrict (T.selfInFamily σ) u
      (fun h => hu ((DFunLike.congr_fun ha u).symm.trans h))
    exact ⟨s.val,hs,hp,hg⟩
  · intro σ u
    by_cases hn : I (single σ.code 1) = 0
    · change I (single σ.code 1) u ≤ 1
      rw [hn]
      exact Nat.zero_le _
    obtain ⟨D⟩ := line σ (.inr hn)
    change I (single σ.code 1) u ≤ 1
    have ha : D.step.I (single σ.code 1) = I (single σ.code 1) := D.agree (T.selfInFamily σ)
    rw [← ha]
    exact D.step.pair.simple (T.selfInFamily σ) u
  · intro σ hr hb ho
    obtain ⟨D⟩ := line σ (.inl hb)
    have L := D.step.line (sep σ)
    obtain ⟨s,n,hp,hg,hn,hJ,hz⟩ := InitialZero.of_unitaryLine
      (S := (T.familySpectrum σ).system) L (T.selfInFamily σ) (T.reducedInFamily σ hr) hb ho
    exact ⟨s.val,n,hp,hg,hn,hJ,hz⟩
  · intro σ hσ
    obtain ⟨hm,hp⟩ := contains_pair hσ
    obtain ⟨D⟩ := line σ (.inl hm)
    obtain ⟨s,hs,_⟩ := D.step.remove (T.selfInFamily σ) hp
    refine ⟨s.val,?_⟩
    change single σ.code 1 ≤ I (single s.val.code 1)
    rw [← D.agree s]
    exact hs
  · intro t ht hb σ hi
    have hi' : I (single t.code 1) σ.code ≠ 0 := Nat.ne_of_gt (single_le_iff.mp hi)
    have hn : I (single t.code 1) ≠ 0 := fun e => hi' (by rw [e]; rfl)
    obtain ⟨D,s,hs,⟨P⟩⟩ := packet t ht hb hn
    have ha : D.step.I (single s.val.code 1) = I (single t.code 1) :=
      (D.agree s).trans (by rw [hs])
    have hm : (b,1) ∉ (T.familySpectrum t).system.param s := by
      change (b,1) ∉ s.val.param T.L
      rw [hs]
      exact hb 1
    have L := D.step.line (sep t)
    obtain ⟨⟨x,y,he,hg,hx,hy⟩,hJ⟩ := initialIsolated _ _ _ _ _ s hm L P
    have hst : s.val.code = t.code := congrArg TableOcc.code hs
    change single s.val.code 1 ≤ T.jac b 1 (single x.val.code 1) at hx
    change single s.val.code 1 ≤ T.jac b 1 (single y.val.code 1) at hy
    rw [hst] at hx hy
    refine ⟨⟨x.val,y.val,ha.symm.trans he,hg,hx,hy⟩,?_⟩
    have hn' : D.step.I (single s.val.code 1) σ.code ≠ 0 :=
      fun h => hi' ((DFunLike.congr_fun ha σ.code).symm.trans h)
    obtain ⟨z,hz,_,_⟩ := D.step.pair.restrict s σ.code hn'
    change z.val.code = σ.code at hz
    have hmz : single z.val.code 1 ≤ D.step.I (single s.val.code 1) := by
      rw [hz]
      exact single_le_iff.mpr (Nat.pos_of_ne_zero hn')
    have hout : T.jac b 1 (single z.val.code 1) = single s.val.code 1 := hJ z hmz
    rw [hz,hst] at hout
    exact hout

end Langlands.Endoscopy.CoTempered
