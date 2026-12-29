import Langlands.Stabilization.Ordinary.Local.JordanGermDimension
import Langlands.Stabilization.Ordinary.Local.TraceJordanCoverProof
import Langlands.Stabilization.Ordinary.Local.TraceGermDimensionProof
import Langlands.TraceFormula.Ordinary.ComponentLocal

/-! # Counting the Jordan pairs for ordinary tests with central character -/

open TopologicalSpace AlgebraicGeometry Langlands.AlgebraicGeometry.PointTopology
open Langlands.Global Langlands.Endoscopy.Global Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

private theorem sigma_of_closed {K : Type} [Field K] [CharZero K] [TopologicalSpace K]
    [ValuativeRel K] [IsNonarchimedeanLocalField K] (C : Component K)
    {Z : Set C.points} (h : IsClosed Z) : IsSigmaCompact Z := by
  let := C.reductive.isAffineHom
  let := isAffine_of_isAffineHom C.G.X.hom
  let := C.reductive.smooth
  have : LocallyCompactSpace C.points := rationalPoint_locallyCompactSpace K C.G
  have : SecondCountableTopology C.points := rationalPoint_secondCountableTopology K C.G
  exact isSigmaCompact_univ.of_isClosed_subset h (Set.subset_univ _)

private theorem jordan_bound {F : Type} [Field F] [NumberField F] {v : FinitePlace F}
    (H : LocalTestData (Sum.inr v : Place F))
    (hZ : ∀ i, IsClosed (Set.range (H.embed i))) : JordanGermBound.{s} H := by
  classical
  intro m hc J n ρ hz π p D S U hS hU A Q
  let : Fintype H.I := @Fintype.ofFinite _ H.finite
  let : ValuativeRel (AtPlace F (Sum.inr v)) := (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField (AtPlace F (Sum.inr v)) := (CompletionPadic.topologicalData v).localField
  have hσ (i) := sigma_of_closed (H.C i) (hZ i)
  choose R hcard hcov using fun i =>
    traceJordanCover F v H i J (n i) (ρ i) D (S i) (U i) (hS i) (hU i)
  obtain ⟨hfd, hd⟩ := traceGermDimension F v H m hc hσ J n ρ hz ↑D
    D.finite_toSet.isCompact R hcov
  exact ⟨hfd, hd.trans (Finset.sum_le_sum fun i _ => hcard i)⟩

theorem jordanGermDimension : JordanGermDimensionStatement.{s} := by
  intro F _ _ v
  refine ⟨fun H => jordan_bound H, ?_⟩
  intro G Z ζ K
  apply jordan_bound
  intro i
  have : T2Space (AtPlace F (Sum.inr v)) := inferInstanceAs (T2Space (FiniteCompletion F v))
  exact Langlands.TraceFormula.Ordinary.RationalTest.center_closed (Z.localTorus (.inr v)) i

end Langlands.Stabilization.Ordinary.Local
