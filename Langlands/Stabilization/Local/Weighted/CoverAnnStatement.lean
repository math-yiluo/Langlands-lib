import Langlands.Stabilization.Local.Weighted.CoverInductionStatement
import Langlands.Stabilization.Local.Weighted.CoverUnipotentStatement
import Langlands.Stabilization.Local.Weighted.Expansions.Rho

/-! # The induced covering maps on quotients by the induction kernels -/

noncomputable section
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm CentralCoverChart Expansions
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj

/-- Passage to the unipotent quotients in III.3.2(2), given the realization
of the local test duals by distributions on unipotent orbits. -/
def CoverAnnLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S M N : SourceSpace F}
    (C : CentralCoverChart G S) (D : CentralCoverChart M N)
    (L : SourceLevi G M) (K : SourceLevi S N) (laws : DescentLaws.{0}),
    C.LeviPassage D L K → C.RegularPassage → D.RegularPassage →
    (∃ V, D.Representatives V) → HasCuts G C.downstairs → HasCuts S C.upstairs →
    HasCuts M D.downstairs → HasCuts N D.upstairs →
    InductionOrbits L C.downstairs D.downstairs → InductionOrbits K C.upstairs D.upstairs →
    {x | unipotentPoint x} ⊆ D.upstairs → {y | unipotentPoint y} ⊆ contracting M →
    ∀ (p : Filter N.tests.Index) (r : Filter M.tests.Index),
    geometricAt N.tests p = unip N → geometricAt M.tests r = unip M →
    ∃ U : D.Passage,
    ∃ (P : geometricAt N.tests p →ₗ[ℂ] geometricAt M.tests r)
      (R : geometricAt M.tests r →ₗ[ℂ] geometricAt N.tests p),
      (∀ a, ∃ x : geomIn N D.upstairs, x.val = a.val ∧ (U.forward x).val = (P a).val) ∧
      (∀ b, ∃ y : geomIn M D.downstairs, y.val = b.val ∧ (U.reverse y).val = (R b).val) ∧
      Function.RightInverse R P ∧
      ∃ (hP : orbitalAnn p (K.constant laws) ≤ (orbitalAnn r (L.constant laws)).comap P)
        (hR : orbitalAnn r (L.constant laws) ≤ (orbitalAnn p (K.constant laws)).comap R),
        Function.RightInverse
          ((orbitalAnn r (L.constant laws)).mapQ (orbitalAnn p (K.constant laws)) R hR)
          ((orbitalAnn p (K.constant laws)).mapQ (orbitalAnn r (L.constant laws)) P hP)

#check Langlands.Stabilization.Local.Weighted.CoverAnnLaws
end Langlands.Stabilization.Local.Weighted
