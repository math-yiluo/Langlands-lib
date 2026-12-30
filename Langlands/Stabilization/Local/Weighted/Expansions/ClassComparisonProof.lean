import Langlands.Stabilization.Local.Weighted.Expansions.ClassComparison
import Langlands.Stabilization.Local.Weighted.Expansions.InducedComparisonProof
import Langlands.Stabilization.Local.Weighted.Expansions.CentralizerReductionProof
import Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicLawsProof
import Langlands.Stabilization.Local.Weighted.Expansions.LatticeLawsProof

/-! # Exclusion of exceptional maximal primed classes and comparison of coefficients -/

noncomputable section
open Classical Filter Langlands.Endoscopy.Weighted.LogGerm
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z a b h

/-- Under the reductions of III.7.4(i), the endoscopic and ordinary tensors agree
for nonmaximal classes, and for every class when there are no exceptional parameters. -/
theorem classComparison : ClassComparisonStatement.{u,v,w,x,y,z,a,b,h} := by
  intro A p W _ _ F _ _ _ _ _ N hN I K _ _ L X R O δ exceptional D G hG hS J hJ hj
  have misses (s : R.Slots J) (he : exceptional s.1) (hc : R.CoversRoots s.1) :
      ∃ β ∈ R.S' s.1, β ∉ s.2.val := by
    rcases hj with hne | hnone
    · by_contra! hall
      have hle : Submodule.span ℤ (R.S' s.1 : Set (K → ℤ)) ≤ s.2.val :=
        Submodule.span_le.mpr fun β hβ => hall β hβ
      have hmap : s.2.val.map (integralPull X.M) = J := (Finset.mem_filter.mp s.2.property).2
      apply hne
      refine le_antisymm (le_of_mem_classes hJ hS) (le_of_mem_classes hG ?_)
      intro α hα
      rw [← hmap]
      exact Submodule.map_mono hle (hc α hα)
    · exact (hnone s.1 he).elim
  refine ⟨misses, ?_⟩
  cases D with
  | identity T =>
    change rhoIdentityJ (T.recursion O δ) J T.v = _
    rw [rhoIdentityJ_eq]
    change O.rho J (forgetStable p T.s T.v) = _
    rw [T.transfer]
  | induced U hp hs => exact U.compare_rho hN hp J (hs J hJ)
  | centralizer covers C ho hn =>
    exact (C J hJ).compare_rho (fun s => hn J hJ s fun he => misses s he (covers _ he)) O (ho J hJ)

end Langlands.Stabilization.Local.Weighted.Expansions
