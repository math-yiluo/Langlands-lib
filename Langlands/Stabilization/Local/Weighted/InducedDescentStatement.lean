import Langlands.Stabilization.Local.Weighted.InducedDescent

/-! # Invariant induction and its power estimate -/

noncomputable section
open Classical Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

/-- The induction lemma of MW II.1.7 and its bound (12), given descent on the
translated orbits, compatible parameters and specialization to the inducing Levi. -/
def InducedDescentLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Λ : Type} [SemilatticeInf Λ]
    [OrderTop Λ] [OrderBot Λ] [Fintype Λ] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Λ → SourceSpace F} {m : Λ}
    (D : InductionInterval.{w,v} Y m E), D.S.FiniteDescent →
    (∀ l, (D.G l).FiniteDescent) → (∀ p, D.Compatible p) →
    (∀ p x, D.GeneralDescent p x) → (∀ p, D.Specializes p) →
    let g := D.G ⊥
    (∃ s : ℝ, 0 < s ∧ ∀ (p : rationalPoints (Y ⊤).G) (x : (Y ⊥).tests.Q),
      let y := D.S.I.integral (D.c.dualMap (g.d p).val) x
      Tendsto (D.phi p x) (g.approach p) (𝓝 y) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in g.approach p, ‖y - D.phi p x a‖ ≤ C * g.r p a ^ s) ∧
    ∀ δ ∈ Submodule.span ℂ (Set.range g.d),
      D.c.dualMap δ.val ∈ sourceGeom (Y m) ∧
      D.S.I.integral (D.c.dualMap δ.val) = ∑ l,
        D.D.coeff false ⊥ ⊤ m l • (D.ct l).dualMap ((D.G l).I.integral δ.val)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.InducedDescentLaws
