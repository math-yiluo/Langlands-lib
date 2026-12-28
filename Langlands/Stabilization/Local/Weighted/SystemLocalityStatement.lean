import Langlands.Stabilization.Local.Weighted.GeometricSystem
import Langlands.TraceFormula.Local.EquisingularCriterionStatement

/-! # Equality of the two measured rows near an equisingular class -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open GMFamily TraceFormula.Local Twisted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

/-- Near an equisingular point, equality extends to arbitrary geometric
distributions carried on sets whose closures lie in the saturated neighborhood. -/
def SystemLocalityLaws : Prop :=
  EquisingularCriterionStatement.{0,w,w} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Λ : Type} [SemilatticeInf Λ]
    [OrderTop Λ] [OrderBot Λ] [Fintype Λ] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Λ → SourceSpace F}
    (H : SystemIntervals.{w,v} Y E) {N : Type} [PartialOrder N] [Fintype N]
    {G : N → SourceSpace F} {L : ∀ i, SourceLevi (G i) (Y ⊤)} {A : PointFamily.{w} L}
    (P : PointMeasures A), (∀ p, H.g.d p = P.generator p) →
    (∀ y, ‖((Y ⊤).D.ω y : ℂ)‖ = 1) →
    (∀ p, FiniteOrbits (rationalTwist (Y ⊤).α) (closure (pointOrbit (Y ⊤) p))) →
    H.ClassInvariant → H.Compatible →
    let S := ((H.D ⊥).lower ⊥).L
    let I := ((H.D ⊤).G ⊥).I.row
    ∀ (p : rationalPoints (Y ⊤).G) (C : PointCentralizer (Y ⊥).α (S.chart.j p)),
    (∃ j : identityComponent C.Z ⟶ (Y ⊤).G,
      j ≫ S.levi ≫ S.incl = identityComponentι C.Z ≫ C.i) →
    (∀ᶠ y in 𝓝 p, let D := H.g.A y
      let Q := H.g.Q y
      (∀ β ∈ Q.roots, ¬ Q.U β ≤ D.jordan.extensionLevi Q.K) ∧
      (∃ j : D.E →ₗ[ℝ] E, H.U y ⊆ Q.roots.image j) ∧
      ∀ x ∈ H.T y, ∃ β ∈ H.U y, ∃ s : ℚ, 0 < s ∧ x = (s : ℝ) • β) →
    ∃ V ∈ 𝓝 p, IsOpen V ∧
      (∀ y ∈ V, H.T y = ∅ ∧ H.U y = ∅ ∧ H.systemIntegral P (H.g.d y) = I (H.g.d y)) ∧
      ∀ (δ : sourceGeom (Y ⊤)) O, Carried (M := Y ⊤) δ O →
        closure O ⊆ {q | ∃ y ∈ V, q ∈ pointOrbit (Y ⊤) y} → H.systemIntegral P δ = I δ

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.SystemLocalityLaws
