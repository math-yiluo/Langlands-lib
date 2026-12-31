import Langlands.Stabilization.Local.Archimedean.RealDefectLink

/-! # The two surviving Levi terms and support of the compact defect (MW IX.8.3) -/

noncomputable section
open Classical Finset Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Local.Archimedean

private theorem avoids_subset {M : RealLevi} {D : Submodule ℂ (M.smoothTest →ₗ[ℂ] ℂ)}
    {δ : D} {B H : Set (rationalPoints M.G)} (h : M.Avoids δ B) (hH : H ⊆ B) : M.Avoids δ H := by
  apply Disjoint.mono_right _ h
  rintro x ⟨y, t, ht, rfl⟩
  exact ⟨y, t, hH ht, rfl⟩

set_option maxHeartbeats 1600000 in
/-- Keep both extreme terms of the compact integral expansions. Descent of the
invariant sum then lets one use a matching presentation for the support bound. -/
theorem realDefectLink : RealDefectLinkStatement := by
  intro geom link regroup hc hs ho he hf A C W _ _ D ind links
  obtain ⟨above, lower, _⟩ := ind
  obtain ⟨coord, fibres, _⟩ := links
  obtain ⟨ordinary, endo, _⟩ := geom link regroup D.O D.S D.c D.c' coord D.E D.U D.P D.R D.X fibres
  -- Only the ambient group of each component contributes to the top slot.
  have topRow (orb : Dist A) (f : C.Q) : D.S.ordinary orb f = D.S.row orb ⊤ (D.c ⊤ f) := by
    simp only [RealLeviSlots.ordinary, RealLeviSlots.row, LinearMap.sum_apply, LinearMap.comp_apply]
    apply sum_congr rfl
    intro p _
    rw [sum_eq_single_of_mem (D.O p).N.top (mem_filter.mpr ⟨mem_univ _, (D.S.top p _).mpr rfl⟩)]
    · rw [coord.2 p f, (link (D.O p).N (D.S.ord p)).2.1]
    · intro h hh hn
      exact (hn ((D.S.top p h).mp (mem_filter.mp hh).2)).elim
  have identity (d : ∀ e, D.U e) (f : C.Q) : D.compactDefect d f =
      D.S.row (D.transfer d) ⊥ (D.thetaDefect f) + D.defect d f := by
    simp only [RealKData.compactDefect, RealKData.thetaDefect, RealKData.defect,
      LinearMap.sub_apply, LinearMap.sum_apply]
    -- Remove the bottom term first. Properness keeps the top in the remaining sum.
    rw [endo, ordinary, ← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ ⊥),
      sum_eq_single_of_mem ⊤ (mem_erase.mpr ⟨Ne.symm D.proper, mem_univ _⟩)]
    · rw [lower d f ⊥ D.proper, map_sub, topRow]
      have endTop : (∑ e, (D.X d f e).lower ⊤ (D.c' ⊤ f)) =
          ∑ e, (D.P e).invariant (D.R e) (d e) f :=
        sum_congr rfl fun i _ => (fibres d f i).2.2
      rw [endTop]
    · intro i hi hn
      rw [lower d f i hn, above i (mem_erase.mp hi).1, sub_self]
  refine ⟨identity, fun supp => ⟨?_, fun desc => ?_⟩⟩
  · intro p δ hδ d hd f
    rw [identity, hd, supp.2.2.2 p δ hδ]
  have indep (d d' : ∀ e, D.U e) (h : D.transfer d = D.transfer d') :
      D.compactDefect d = D.compactDefect d' := by
    apply LinearMap.ext
    intro f
    rw [identity, identity, RealKData.defect, RealKData.defect, desc d d' h, h]
  refine ⟨indep, ?_⟩
  intro f p
  -- Transport the individual bounds to a single compact set on component p.
  have suppE (i : D.J) := (((hf hc hs ho he (D.P i).N (D.P i).S (D.P i).bounded
    (D.P i).descends).1 (D.P i).F).2.1 f).1
  unfold HasRealOrbitalBound at suppE
  choose H hH vanish using suppE
  obtain ⟨B, hB, cover⟩ := supp.2.1 p H hH
  have componentLaws (t : D.K) := ((hc (D.O t).M.α (D.O t).M.V (D.O t).N.C (D.O t).N.Y).2
    (D.O t).N.pair (D.O t).M.D.dg (D.O t).D (D.O t).N.span)
  obtain ⟨K, hK, vanishOrd⟩ := (componentLaws p).2 (supp.1 p) (D.O p).N.top
    (CompactSystem.representative (D.O p).N.tests ((D.O p).test f))
  refine ⟨B ∪ K, hB.union hK, ?_⟩
  intro δ hδ hδUnion d' hd'
  -- Replace the given presentation by one avoiding the chosen endoscopic bounds.
  obtain ⟨d, hd, hdH⟩ := cover δ hδ (avoids_subset hδUnion Set.subset_union_left)
  change D.transfer d = _ at hd
  rw [indep d' d (hd'.trans hd.symm), RealKData.compactDefect, LinearMap.sub_apply,
    LinearMap.sum_apply, hd]
  have hE : (∑ i, (D.P i).row (d i) f) = 0 := sum_eq_zero fun i _ => vanish i _ (hdH i)
  have hO : realComponentSum D.O ((D.chart p).embed δ) f = 0 := by
    simp only [realComponentSum, LinearMap.sum_apply, LinearMap.comp_apply]
    apply sum_eq_zero
    intro t _
    by_cases ht : t = p
    · subst t
      rw [(D.chart p).here δ hδ]
      exact vanishOrd δ (avoids_subset hδUnion Set.subset_union_right)
    · rw [(D.chart p).away δ hδ t ht]
      have hl : IsLinearMap ℂ (fun d => (D.O t).N.onTest d) := (componentLaws t).1 (D.O t).N.top
      have hz : (D.O t).N.onTest 0 = 0 := hl.map_zero
      rw [hz]
      rfl
  rw [hE, hO, sub_zero]

end Langlands.Stabilization.Local.Archimedean
