import Langlands.Endoscopy.Tempered.OuterSupportStatement
import Langlands.Endoscopy.Tempered.OuterRemovalProof
import Langlands.Endoscopy.Tempered.FullLocalizationProof
import Langlands.Endoscopy.Tempered.TableWeakProof
import Langlands.Endoscopy.Tempered.TwoCosetDetectionProof
import Langlands.Endoscopy.Tempered.SimultaneousTestsProof

/-! # Isolating and normalizing the outer summand -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Simultaneous Langlands.Endoscopy.Classification
universe u v w i g r o a j y t l q x c G V f h s b W Y k R d m n α β γ δ

namespace OuterAuxiliary
variable {X : Type x} {N : Lifts.{x,c} X} {F : Type f}
    {D : Place.{x,c,G,V,f,h} N F} {i₀ : X}

private theorem full {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (hp : P.B.Presents P.x) (ht : P.x.G.Tempered P.x.ψ) (ho : P.OuterData)
    {e σ} (h : P.FullSourceAt D i₀ e σ) : ∃ t, (D.pair i₀).op t ≠ 0 := by
  have hb : Generic.TemperedBlocks (P.B.P P.x) := hp.2.mp ht
  have hdet := (outerRemoval P ho).1
  rw [hb.sArthur_eq_zero, add_zero] at hdet
  obtain ⟨f, hf, _, hn⟩ := hdet
  obtain ⟨t, _, hval, _⟩ := fullLocalization P D i₀ e σ h f hf
  exact ⟨t, hval.symm ▸ hn⟩

private theorem detect (h : OuterAuxiliary.{u,v,w,i,g,r,o,a,j,y,t,l,q} D i₀) :
    ∃ p, (D.pair i₀).op p ≠ 0 := by
  obtain ⟨P, hP⟩ := h
  rcases hP with ⟨hd, φ, inc, proj, hr, he, ha⟩ | ⟨hp, ht, ho, e, σ, hs⟩
  · let M := TablePlace.localModel D i₀
    let T : P.OperatorModel.{u,v,w,i,g,r,o,a,f,h,V} (D.pair i₀) φ :=
      ⟨M.V, inc, proj, hr, M.R, he, fun f => M.action (φ f), ha,
        fun f => (M.hasFiniteTrace (φ f)).1⟩
    have hop := (tableTrace.{u,v,w,i,g,r,o,a,f,h,V,r,r} P (D.pair i₀) φ T).1
    rcases hd with hA | hA <;> obtain ⟨A⟩ := hA
    · exact (P.detect A hop).1
    · let : LocallyCompactSpace P.H := (P.B.group P.x).identity.isOpen.locallyCompactSpace
      have : P.haar.IsHaarMeasure := BaseChange.isHaarMeasure_comap_subtypeVal P.H
        (P.B.group P.x).identity.isOpen (P.B.group P.x).haar
      obtain ⟨_, f, hf, hn⟩ := twoCosetDetection P A
      exact ⟨φ f, by rw [hop, hf]; exact hn⟩
  · exact full hp ht ho hs

end OuterAuxiliary

set_option maxHeartbeats 700000 in
/-- Restrict a single scalar to all ordered matches and then remove it on
both the supported packet tests and the original simultaneous test space. -/
theorem outerSupport :
    OuterSupportStatement.{u,v,w,i,g,r,o,a,j,y,t,l,q,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,α,β,γ,δ} := by
  intro P hp ht ho X _ N F D i₀ hD hsum hloc haux L _ Λ _ coord hinj hcov htr hreal
  obtain ⟨e, σ, hs, htgt⟩ := hloc
  have h₀ := OuterAuxiliary.full hp ht ho hs
  have hv : ∀ v, ∃ p, ((D.aux v).pair i₀).op p ≠ 0 :=
    fun v => OuterAuxiliary.detect (haux v)
  have hi : LinearIndependent ℂ D.comparison.arch := by
    have hind := leviIsolation L coord hinj hcov htr
    refine Fintype.linearIndependent_iff.mpr fun f hf =>
      Fintype.linearIndependent_iff.mp hind f ?_
    funext t
    obtain ⟨t', ht'⟩ := hreal t
    simpa only [Finset.sum_apply, Pi.smul_apply, ht', Pi.zero_apply] using congrFun hf t'
  obtain ⟨_, _, _, _, hfac, htrans⟩ := simultaneousTests D hD
  obtain ⟨a, _, heq⟩ := restrictedComparison D.comparison hsum hfac htrans hi i₀ hv h₀
  have hb : Generic.TemperedBlocks (P.B.P P.x) := hp.2.mp ht
  have remove := (outerRemoval P ho).2
  rw [hb.sArthur_eq_zero, add_zero] at remove
  have ha := remove a (by
    intro f hf p hm
    obtain ⟨t, _, hval, hmatch⟩ := fullLocalization P D.distinguished i₀ e σ hs f hf
    obtain ⟨q, hq, hvalue⟩ := hmatch htgt p hm
    exact hvalue.symm.trans ((heq t q hq).trans (congrArg (a * ·) hval)))
  refine ⟨ha.2, ?_⟩
  intro t q hm
  exact (heq t q hm).trans (by rw [ha.1, one_mul]; rfl)

end Langlands.Endoscopy.Tempered
