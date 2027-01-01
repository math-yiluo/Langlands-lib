import Langlands.Stabilization.Local.Weighted.Expansions.FamilyComparison
import Langlands.Stabilization.Local.Weighted.Expansions.FibreComparisonProof
import Langlands.Stabilization.Local.Weighted.Expansions.RegularRestrictionProof
import Langlands.Stabilization.Local.Weighted.TransferFibresProof

/-! # Passage from semisimple fibres to all geometric distributions -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances

namespace SpanningExpansions

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}

private theorem at_system {P : SystemDomain} (h : SystemDomain.assertion P t L) :
    ComparisonAssertion (SystemDomain.rows P) t L := by
  rintro _ ⟨C, B, hC, rfl⟩
  exact h C hC B

private theorem specialize_hypotheses {P : SystemDomain}
    (ih : LocalInductionHypotheses (SystemDomain.assertion P) t L) :
    LocalInductionHypotheses (ComparisonAssertion (SystemDomain.rows P)) t L :=
  ⟨fun s hs A => at_system (ih.1 s hs A), fun A hA => at_system (ih.2 A hA)⟩

/-- The same kernel argument works for either choice of the permitted generators. -/
private theorem compare {U : ComparisonDomain} {C : ComparisonInputs t L} {D : C.E.Fibres}
    {laws : DescentLaws.{0}} {allowExceptions : Bool}
    (hs : SpanningExpansions U C laws D allowExceptions)
    (ih : LocalInductionHypotheses (ComparisonAssertion U) t L) (he : C.expands)
    (hr : EndoscopicWeightedIdentityRegular C) : C.onFibres D ∧ EndoscopicWeightedIdentity C := by
  let K := LinearMap.ker (C.E.integral C.stable - C.invariant.integral)
  have memK (v : Dist M.tests) : v ∈ K ↔ C.E.integral C.stable v = C.invariant.integral v :=
    LinearMap.mem_ker.trans sub_eq_zero
  have hequi : equisingularSupport L ≤ K := by
    refine iSup_le fun O => iSup_le fun hO => ?_
    have hm := ((equisingularComparisonLaws L).2.2 t).1 C he hr O hO
    rw [((sourceStabilityLaws M X).2.2 _ _).1] at hm
    intro v hv
    exact (memK v).mpr (hm v hv)
  have fibres := transferFibresLaws.2 t L laws
  have hgeom : sourceGeom M ≤ K := by
    rw [fibres.1 C.E D]
    refine iSup_le fun i => iSup_le fun c => ?_
    refine (hs i c).trans (sup_le hequi (Submodule.span_le.mpr ?_))
    rintro _ ⟨V, _, rfl⟩
    obtain ⟨O, v, hv, ⟨pair⟩⟩ := (fibreComparison t L U C laws i (D i) c V).2.1
    rw [← hv]
    exact (memK v.val).mpr ((centralComparisonLaws t L C U laws ih he hr).1 O v pair).2
  have h : EndoscopicWeightedIdentity C := by
    rw [EndoscopicWeightedIdentity, ((sourceStabilityLaws M X).2.2 _ _).1]
    exact fun v hv => (memK v).mp (hgeom hv)
  exact ⟨(fibres.2.1 C D).1.mp h, h⟩

end SpanningExpansions

/-- Use the regular comparison on the equisingular part and central translation
on the remaining generators, specializing to every system in the inner case. -/
theorem familyComparison : FamilyComparisonStatement := by
  intro F _ _ _ _ _ X M t L laws
  constructor
  · intro U C D ih he hr hs
    refine ⟨?_, SpanningExpansions.compare hs ih he hr⟩
    exact fun i c V => ((fibreComparison t L U C laws i (D i) c V).2.2.2 ih he hr).1
  intro P C D
  constructor
  · intro B i c V
    exact (fibreComparison t L (SystemDomain.rows P) (C.atSystem B) laws i (D i) c V).2.2.1
  intro ih he hm hs
  have hi := SpanningExpansions.specialize_hypotheses ih
  have h (B : LocalSystemB X) := SpanningExpansions.compare (hs B) hi (he B)
    ((regularRestriction t L (C.atSystem B)).2 (hm B))
  exact ⟨fun B => (h B).1, fun B => (h B).2⟩

end Langlands.Stabilization.Local.Weighted.Expansions
