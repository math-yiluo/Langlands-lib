import Langlands.Stabilization.Global.StandardTransition

/-! # Solving the standard character equations within each finite class -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.Global
universe i r k z y t

namespace LocalFamily.Expansion.Composition
variable {A : LocalFamily.{i,r}} {P : LocalFamily.Expansion.{i,r,k,z} A}
  (C : Composition.{i,r,k,z,y,t} P)

private def below (a : C.Std) : Set C.Std := {b | C.key b = C.key a ∧ C.norm b ≤ C.norm a}

private theorem decreases (a b : C.Std) (hb : b ∈ C.rest a) :
    (C.below b).ncard < (C.below a).ncard := by
  obtain ⟨_,hn,_,hk⟩ := C.constituents a b hb
  have hf : (C.below a).Finite := (C.finite _).subset fun _ h => h.1
  refine Set.ncard_lt_ncard ⟨?_,?_⟩ hf
  · exact fun c hc => ⟨hc.1.trans hk,hc.2.trans hn.le⟩
  · exact fun h => hn.not_ge (h (show a ∈ C.below a from ⟨rfl,le_rfl⟩)).2

private def ev (f : C.Std → ℂ) : (C.Std →₀ ℤ) →ₗ[ℤ] ℂ :=
  Finsupp.lift ℂ ℤ C.Std (C.applyRow f)

private def Strict (a b : C.Std) : Prop :=
  C.norm b < C.norm a ∧ C.coord b = C.coord a ∧ C.key b = C.key a

private theorem solve (a : C.Std) : ∃ n : C.Std →₀ ℤ, n a = 1 ∧
    (∀ b, n b ≠ 0 → b ≠ a → C.Strict a b) ∧ ∀ f, C.ev f n = f a := by
  induction a using (measure (fun c => (C.below c).ncard)).wf.induction with
  | h a ih =>
    choose n _hsingle hs hev using fun b : ↥(C.rest a) => ih b.val (C.decreases _ _ b.property)
    let d := ∑ b : ↥(C.rest a), (C.mult a b.val : ℤ) • n b
    have hd (c : C.Std) (hc : d c ≠ 0) : C.Strict a c := by
      simp only [d, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hc
      obtain ⟨b,_,hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      obtain ⟨_,hnorm,hcoord,hkey⟩ := C.constituents _ _ b.property
      by_cases he : c = b.val
      · subst c
        exact ⟨hnorm,hcoord,hkey⟩
      obtain ⟨hn',hc',hk'⟩ := hs b c (right_ne_zero_of_mul hb) he
      exact ⟨hn'.trans hnorm,hc'.trans hcoord,hk'.trans hkey⟩
    refine ⟨Finsupp.single a 1 - d,?_,?_,?_⟩
    · have hz : d a = 0 := Classical.byContradiction fun ha => (lt_irrefl _) (hd a ha).1
      rw [Finsupp.sub_apply,Finsupp.single_eq_same,hz,sub_zero]
    · intro b hb hba
      apply hd b
      intro hz
      exact hb (by rw [Finsupp.sub_apply,Finsupp.single_eq_of_ne hba,hz,sub_zero])
    · intro f
      have hfirst : C.ev f (Finsupp.single a 1) = C.applyRow f a := by
        simp [ev, Finsupp.lift_apply]
      rw [map_sub,hfirst]
      have hsum : C.ev f d = ∑ b ∈ C.rest a, (C.mult a b : ℂ) * f b := by
        rw [← Finset.sum_attach (C.rest a) (fun b => (C.mult a b : ℂ) * f b)]
        simp only [d,map_sum,map_smul,hev,zsmul_eq_mul,Int.cast_natCast]
        rfl
      rw [hsum,applyRow,add_sub_cancel_right]

end LocalFamily.Expansion.Composition

theorem standardTransition : StandardTransitionStatement.{i,r,k,z,y,t} := by
  intro A P C
  choose n hn hs hev using C.solve
  refine ⟨n,hn,fun a b hb hba => (hs a b hb hba).1,?_,?_,?_⟩
  · intro a b hb
    by_cases hba : b = a
    · rw [hba]
    exact (hs a b hb hba).2.1
  · intro a b hb
    by_cases hba : b = a
    · rw [hba]
    exact (hs a b hb hba).2.2
  · intro f a
    simpa only [LocalFamily.Expansion.Composition.ev, Finsupp.lift_apply, Finsupp.sum,
      zsmul_eq_mul] using (hev a f).symm

end Langlands.Stabilization.Global
