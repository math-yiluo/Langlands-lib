import Langlands.Stabilization.Spectral.SharpFamily
import Langlands.Stabilization.Spectral.SharpEndoscopicProof
import Langlands.Stabilization.Spectral.AdelicStableProjectionProof
import Langlands.Stabilization.Spectral.AdelicTransferRealizationProof
import Langlands.Stabilization.Spectral.AdelicLevelSumProof

/-! # Proof of the decomposition and insertion in the endoscopic sum -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral

open Langlands.Global GroupScheme TraceFormula.TwistedDiscrete AdelicTwist.Stability Sharp

universe v w v' w' u t z

theorem sharpFamily : SharpFamilyStatement.{v,w,v',w',u,t,z} := by
  intro F _ _ G _ _ _ D K ram I S A M _ _ T B E ν H N hE V U hr h hV f
  have hr' : places ram ⊆ places V := Finset.disjSum_mono Finset.Subset.rfl hr
  have h' : places V ⊆ places U := Finset.disjSum_mono Finset.Subset.rfl h
  have step (j : E.J) := sharpEndoscopic (H.data j) (H.form j) (H.factors j) hr' h' hV f
  have hfin := (sharpLevels B hr' (Finset.Subset.refl _) hV f).1
  refine ⟨?_, hfin, ?_, ?_, ?_⟩
  · intro g hg
    have hu := hg.choose_spec.1
    have hs := adelicLevelSum S N E.r E.E E.weight (fun j => (E.source j).rows.total)
      (fun j => (adelicTransferRealization (E.source j).tests (E.source j).rows
        (E.source j).norms N (E.source j).stable (hE.each j).induction
        (hE.each j).bounds (hE.each j).coherent (hE.each j).comparison).1)
      E.level hE.support hE.archimedean
    refine Eq.trans ?_ (((hs.2.2 V hr).2 g hu.isUnitOff).2.1 ν).symm
    apply Finset.sum_congr rfl
    intro j hj
    exact congrArg (E.weight j * ·) (H.compares V hr j hj f g hg)
  · intro χ
    apply Finset.sum_congr rfl
    intro j _
    rw [(step j).2.2.1 χ, mul_ite, mul_zero]
  · intro χ
    have hsub : E.E V ⊆ E.E U := fun j hj =>
      (E.level U (hr.trans h) j).mpr (((E.level V hr j).mp hj).trans h)
    unfold Family.value
    refine Eq.trans (Finset.sum_subset hsub ?_) ?_
    · intro j _ hj
      have hram : ¬ places (ram ∪ E.r j) ⊆ places V := by
        intro hp
        apply hj
        apply (E.level V hr j).mpr
        intro p hm
        have hmem := hp (show (Sum.inr p : Place F) ∈ places (ram ∪ E.r j) by
          simp [places, hm])
        simpa [places] using hmem
      rw [(step j).2.2.1 χ, (step j).1 hram, ite_self, mul_zero]
    · apply Finset.sum_congr rfl
      intro j _
      rw [(step j).2.2.2.2 χ]
  · let _ := Fintype.ofFinite (A.C (places V))
    unfold Family.value
    rw [tsum_fintype, Finset.sum_comm (s := Finset.univ)]
    apply Finset.sum_congr rfl
    intro j _
    have e := (step j).2.2.2.1
    rw [tsum_fintype] at e
    rw [← Finset.mul_sum, ← e]

end Langlands.Stabilization.Spectral
