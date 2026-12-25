import Langlands.Stabilization.Local.Weighted.FullLeviComparisonStatement
import Langlands.Stabilization.Local.Weighted.WeightedQuotientProof

/-! # Evaluation and transfer at the full Levi -/

noncomputable section
open Classical Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Local.Weighted

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F}
  {W : Type*} [Group W] [TopologicalSpace W]

/-- At an elliptic datum with nonzero center index, the full Levi term is
the transpose of test transfer. -/
private theorem term (e : LocalWeightedDatum X W) (hel : e.datum.IsElliptic)
    (hn : matrixCenterIndex e.datum ≠ 0) : fullLeviTerm e = e.transfer.dualMap := by
  have h : endoscopicFactor e.datum.IsElliptic (matrixCenterIndex e.datum)
      (matrixCenterIndex e.datum) = 1 := by
    rw [endoscopicFactor, ite_eq_left hel, div_self (by exact_mod_cast hn)]
  simp only [fullLeviTerm, endoscopicWeighted, Fintype.sum_unique]
  change endoscopicFactor e.datum.IsElliptic (matrixCenterIndex e.datum)
      (matrixCenterIndex e.datum) • e.transfer.dualMap.comp LinearMap.id = _
  rw [h, one_smul, LinearMap.comp_id]

theorem fullLeviComparisonLaws : FullLeviComparisonLaws := by
  intro F _ _ _ _ _ X
  have hs : fullLeviStable X = LinearMap.id := by
    simp [fullLeviStable, stableWeighted, endoscopicWeighted]
  refine ⟨?_, hs, ?_, ?_⟩
  · intro φ I
    let J := weightedDifference (L := fun _ : Empty => X.tests) (fullLeviJ X) φ I
    have he : J = fullLeviJ X := by simp [J, weightedDifference]
    have hd (T : Dist X.tests) : (sourceChart X).compact.kernel ≤ LinearMap.ker (J T) := by
      rw [he]
      intro f hf
      change T ((sourceChart X).compact.kernel.mkQ f) = 0
      have hz : (sourceChart X).compact.kernel.mkQ f = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hf
      erw [hz, map_zero]
    refine ⟨hd, LinearMap.ext fun T => LinearMap.ext fun x => ?_⟩
    obtain ⟨f, rfl⟩ := (sourceChart X).compact.kernel.mkQ_surjective x
    exact LinearMap.congr_fun (LinearMap.congr_fun he T) f
  · intro R δ f hf
    rw [hs]
    have hδ := (HaarLine.distCoord X.D.dg (stableSourceGeom X R) δ).property.2
    change _ ∈ (stableKernel X.tests (sourceRows X R)).dualAnnihilator at hδ
    exact (Submodule.mem_dualAnnihilator _).mp hδ _ hf
  · intro W _ _ Idx _ E hE A U T J
    have ht (i : Idx) : fullLeviTerm (E i) = (E i).transfer.dualMap :=
      term (E i) (hE i).1 (hE i).2
    have hw : weightedFamilySum A U (fun i => fullLeviTerm (E i)) = T := by
      have he : (fun i => fullLeviTerm (E i)) = (fun i => (E i).transfer.dualMap) := funext ht
      rw [he]
      rfl
    have hj (d : ∀ i, U i) : J (T d) = T d := by
      have hk : LinearMap.ker T ≤ LinearMap.ker (weightedFamilySum A U (fun i => fullLeviTerm (E i))) :=
        le_of_eq (congrArg LinearMap.ker hw.symm)
      exact (endoscopicIntegral_transfer A U _ hk d).trans (LinearMap.congr_fun hw d)
    refine ⟨ht, hj, fun h δ f => ?_⟩
    obtain ⟨d, hd⟩ := h (HaarLine.distCoord X.D.dg (sourceGeom X) δ).property
    have hγ := hj d
    rw [hd] at hγ
    exact LinearMap.congr_fun hγ (HaarLine.testCoord X.D.dg X.tests.Q f)

end Langlands.Stabilization.Local.Weighted
