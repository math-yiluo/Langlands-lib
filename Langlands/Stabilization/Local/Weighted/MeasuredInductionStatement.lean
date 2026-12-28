import Langlands.Stabilization.Local.Weighted.MeasuredInduction
import Langlands.Stabilization.Local.Weighted.InductionSpecialization

/-! # Descent of the induced measured invariant orbital integral -/

noncomputable section
open Classical Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

/-- Invariant descent at general points by compact splitting, then the
induction formula for all geometric distributions with the indicated measures. -/
def MeasuredInductionLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Λ : Type} [SemilatticeInf Λ]
    [OrderTop Λ] [OrderBot Λ] [Fintype Λ] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Λ → SourceSpace F} {m : Λ}
    (D : InductionInterval.{w,v} Y m E),
    (∀ p, D.TestSplitting p → ∀ x, D.GeneralDescent p x) ∧
    (D.S.FiniteDescent → (∀ l, (D.G l).FiniteDescent) → (∀ p, D.Compatible p) →
    (∀ p, D.TestSplitting p) → (∀ p, D.SpecializationCharts p) →
    let g := D.G ⊥
    (∃ s : ℝ, 0 < s ∧ ∀ (p : rationalPoints (Y ⊤).G) (x : (Y ⊥).tests.Q),
      let y := D.S.I.integral (D.c.dualMap (g.d p).val) x
      Tendsto (D.phi p x) (g.approach p) (𝓝 y) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in g.approach p, ‖y - D.phi p x a‖ ≤ C * g.r p a ^ s) ∧
    ∀ {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
      {L : ∀ i, SourceLevi (G i) (Y ⊤)} {H : PointFamily.{w} L} (P : PointMeasures H),
      (∀ p, g.d p = P.generator p) → (∀ y, ‖((Y ⊤).D.ω y : ℂ)‖ = 1) →
      (∀ p, FiniteOrbits (rationalTwist (Y ⊤).α) (closure (pointOrbit (Y ⊤) p))) →
      ∀ δ : sourceGeom (Y ⊤), D.c.dualMap δ.val ∈ sourceGeom (Y m) ∧
        D.S.I.integral (D.c.dualMap δ.val) = ∑ l,
          D.D.coeff false ⊥ ⊤ m l • (D.ct l).dualMap ((D.G l).I.integral δ.val))

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.InductionInterval.TestSplitting
#check Langlands.Stabilization.Local.Weighted.MeasuredInductionLaws
