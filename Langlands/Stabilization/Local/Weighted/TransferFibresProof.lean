import Langlands.Stabilization.Local.Weighted.TransferFibresStatement
import Langlands.Stabilization.Local.Weighted.CentralComparisonProof
import Langlands.Stabilization.Local.Weighted.WeightedQuotientProof

/-! # Comparison on the individual transfers over semisimple classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set Classical
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances

namespace TransferFibres

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem split_stable (Y : StableSpace F) (D : StableFibres Y) :
    stableGeom Y = ⨆ c, D.over c := by
  have hmem (c : D.T) (s : rationalPoints Y.H) (hs : TwistedSemisimple Y.θ s) :
      s ∈ {s | TwistedSemisimple Y.θ s ∧ D.Q.value s = c} ↔ D.Q.value s ∈ ({c} : Set D.T) := by
    simp [hs]
  have hfin (c : D.T) := D.jordan.finiteOrbits (D.reps c) (hmem c)
  refine (geom_eq_iSup (rationalTwist Y.θ) Y.E.project (stableTests Y.s D.Q) D.Q.value
    (fun _ => rfl) D.invariant hfin).trans ?_
  refine iSup_congr fun c => ?_
  unfold StableFibres.over
  rw [stableOver_eq Y D.Q D.jordan (D.reps c) (hmem c),
    (stableTests Y.s D.Q).supported_eq_sum (finite_singleton c), iSup_singleton]

private theorem apply_sum {A : Tests.{0,0}} {W : Type} [Group W] [TopologicalSpace W]
    {I : Type} [Fintype I] (E : I → WeightedTransfer A W)
    (U : ∀ i, Submodule ℂ (Dist (E i).target)) (d : ∀ i, U i) :
    leviTransferSum E U d = ∑ i, (E i).transfer.dualMap (d i).val := by
  rw [leviTransferSum, weightedFamilySum, LinearMap.sum_apply]
  rfl

variable [CharZero F] {X M : SourceSpace F} {L : SourceLevi X M} {t : LocalTriplet X}

private theorem single (E : LeviTransfers L) (i : E.Idx)
    (δ : stableGeom (E.levi i).Y) :
    E.transfer (Pi.single i δ) = (E.levi i).transfer.dualMap δ.val :=
  weightedFamilySum_single (fun j => (E.levi j).entry) (fun j => stableGeom (E.levi j).Y)
    (fun j => (E.levi j).transfer.dualMap) i δ

private theorem span (E : LeviTransfers L) (D : E.Fibres) : sourceGeom M = E.fibreSpan D := by
  classical
  have him : LinearMap.range E.transfer = sourceGeom M := E.image
  rw [← him]
  apply le_antisymm
  · rintro _ ⟨d, rfl⟩
    have he : E.transfer d = ∑ i, (E.levi i).transfer.dualMap (d i).val :=
      apply_sum (fun i => (E.levi i).entry) (fun i => stableGeom (E.levi i).Y) d
    rw [he]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hle : stableGeom (E.levi i).Y ≤ (E.fibreSpan D).comap (E.levi i).transfer.dualMap := by
      rw [split_stable _ (D i)]
      refine iSup_le fun c => Submodule.map_le_iff_le_comap.mp ?_
      exact le_iSup_of_le i (le_iSup_of_le c le_rfl)
    exact hle (d i).property
  · refine iSup_le fun i => iSup_le fun c => ?_
    rintro _ ⟨δ, hδ, rfl⟩
    exact ⟨Pi.single i ⟨δ, hδ.1⟩, single E i ⟨δ, hδ.1⟩⟩

private theorem individual (C : ComparisonInputs t L) (i : C.E.Idx)
    (δ : stableGeom (C.E.levi i).Y) :
    C.E.integral C.stable ((C.E.levi i).transfer.dualMap δ.val) =
      (C.E.ambient i).individual (C.stable i) δ.val := by
  classical
  rw [← single C.E i δ]
  refine (endoscopicIntegral_transfer (fun j => (C.E.levi j).entry)
    (fun j => stableGeom (C.E.levi j).Y) (fun j => (C.E.ambient j).individual (C.stable j))
    C.descends _).trans ?_
  exact weightedFamilySum_single (fun j => (C.E.levi j).entry) (fun j => stableGeom (C.E.levi j).Y)
    (fun j => (C.E.ambient j).individual (C.stable j)) i δ

private theorem test (C : ComparisonInputs t L) (D : C.E.Fibres) :
    EndoscopicWeightedIdentity C ↔ C.onFibres D := by
  rw [EndoscopicWeightedIdentity, ((sourceStabilityLaws M X).2.2 _ _).1, span C.E D]
  constructor
  · intro h i c δ hδ
    have hmem : (C.E.levi i).transfer.dualMap δ ∈ C.E.fibreSpan D :=
      Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem c ⟨δ, hδ, rfl⟩)
    exact (individual C i ⟨δ, hδ.1⟩).symm.trans (h _ hmem)
  · intro h
    have hle : C.E.fibreSpan D ≤ LinearMap.ker (C.E.integral C.stable - C.invariant.integral) := by
      refine iSup_le fun i => iSup_le fun c => ?_
      rintro _ ⟨δ, hδ, rfl⟩
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr ((individual C i ⟨δ, hδ.1⟩).trans (h i c δ hδ)))
    exact fun _ hT => sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hT))

private theorem compare (C : ComparisonInputs t L) (D : C.E.Fibres) (P : ComparisonDomain)
    (laws : DescentLaws.{0}) (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (hex : C.expands) (hreg : EndoscopicWeightedIdentityRegular C)
    (hdev : FibreDevelopments P C laws D) : EndoscopicWeightedIdentity C := by
  apply (centralComparisonLaws t L C P laws ih hex hreg).2
  rw [span C.E D]
  refine iSup_le fun i => iSup_le fun c => ?_
  rintro _ ⟨δ, hδ, rfl⟩
  by_cases hz : (C.E.levi i).transfer.dualMap δ = 0
  · rw [hz]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span (hdev i c δ hδ hz)

private theorem specialize_rows {P : SystemDomain} (h : SystemDomain.assertion P t L) :
    ComparisonAssertion (SystemDomain.rows P) t L := by
  rintro _ ⟨C, B, hC, rfl⟩
  exact h C hC B

private theorem specialize {P : SystemDomain}
    (h : LocalInductionHypotheses (SystemDomain.assertion P) t L) :
    LocalInductionHypotheses (ComparisonAssertion (SystemDomain.rows P)) t L :=
  ⟨fun s hs A => specialize_rows (h.1 s hs A), fun A hA => specialize_rows (h.2 A hA)⟩

end TransferFibres

open TransferFibres in
theorem transferFibresLaws : TransferFibresLaws := by
  intro F _ _ _ _ _
  refine ⟨split_stable, ?_⟩
  intro X M t L laws
  refine ⟨span, fun C D => ⟨test C D, fun P => TransferFibres.compare C D P laws⟩, ?_⟩
  intro C D P ih hex hreg hdev B
  exact TransferFibres.compare (C.atSystem B) D (SystemDomain.rows P) laws
    (specialize ih) (hex B) (hreg B) (hdev B)

end Langlands.Stabilization.Local.Weighted
