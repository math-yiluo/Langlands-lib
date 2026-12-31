import Langlands.Stabilization.Local.WeightedPadic.FiniteJacquetLifts
import Langlands.Stabilization.Local.WeightedPadic.GradedJacquetReduction
import Langlands.Stabilization.Local.WeightedPadic.SourceJacquetActionProof

open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {M N : SourceSpace F}

/-- Any scaled realization of Jacquet evaluation pulls finite-length traces
back to the finite-length span of the Levi. -/
theorem finite_pullback {Q : SourceLevi M N} {L : Tests N →ₗ[ℂ] Tests M} {c : ℂ}
    (hL : Graded.Transfers.{u} Q L c) :
    ∀ x ∈ finiteTraces.{u} M, x.comp L ∈ finiteTraces.{u} N := by
  change finiteTraces.{u} M ≤ (finiteTraces.{u} N).comap L.dualMap
  apply Submodule.span_le.mpr
  rintro _ ⟨π, hπ, A, hl, hA, rfl⟩
  obtain ⟨σ, B, hσ, hlen, hq, hB, htw⟩ := sourceJacquetAction Q π hl A hA
  let t := BaseChange.twistedDistribution N.D.dg σ hσ B
  have ht : Graded.IsJacquetTrace Q π.representation A t := ⟨σ, hσ, B, hq, hB, rfl⟩
  change (BaseChange.twistedDistribution M.D.dg π.representation hπ A).comp L ∈ finiteTraces.{u} N
  rw [hL π.representation hπ A hA t ht]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨SmoothRep.of σ hσ.1, hσ, B, hlen, htw, rfl⟩

/-- The graded construction can use actual constant terms and lifts with
finite-length pullback simultaneously. -/
theorem liftReduction : LiftReduction.{u} := by
  intro formula fin span kernel density realize mackey F _ _ _ _ _ M hM n hn
  obtain ⟨k, N, Q, I, L, hd, hg⟩ :=
    Graded.withRealization formula fin span kernel density realize mackey M hM n hn
  have heq : I = fun i => Graded.induce (Q i) := funext fun i => (hd i).2.2.2.1
  subst I
  refine ⟨k, N, Q, L, ?_, hg⟩
  intro i
  obtain ⟨hN, hdim, hI, _, _, _, hL⟩ := hd i
  exact ⟨hN, hdim, hI, finite_pullback hL⟩

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
