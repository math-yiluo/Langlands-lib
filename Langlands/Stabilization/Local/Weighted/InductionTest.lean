import Langlands.Stabilization.Local.Weighted.InducedDescent
import Langlands.Stabilization.Local.TwistedGeometric
import Langlands.Representation.Hecke.TestFunction

/-! # Ordinary descent data at a general parameter of the inducing Levi -/

noncomputable section
open Classical Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted.InductionInterval

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted HarmonicAnalysis
open Endoscopy.Weighted.LogGerm (Torus)
open Hecke.TestFunction (leftTranslate)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Λ : Type} [SemilatticeInf Λ]
    [OrderTop Λ] [OrderBot Λ] [Fintype Λ] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Λ → SourceSpace F} {m : Λ}
    (D : InductionInterval.{w,v} Y m E) (p : rationalPoints (Y ⊤).G)
    {I : Type} (q : I → rationalPoints (Y m).G) (z : D.Param p)
    (t : ∀ i, Torus F (D.S.A (q i)).T) (e : ∀ i, {r : Λ // r ≤ m} ≃ D.S.indices (q i))
    (r : {r : Λ // r ≤ m}) (x : (Y ⊥).tests.Q)

/-- Local representation on the intermediate group and the two ordinary
orbital descent formulas. The two systems can use different normalizations
of the intermediate orbit measures. -/
def OrdinaryComparison : Prop :=
  let A := (D.G ⊥).A p
  let l := 𝓝[A.directions] z
  let u := fun a => (D.lower r.val).L.chart.j (A.D.cen a * p)
  ∃ (U : SourceLevi (Y r.val) (Y m)) (c : (Y r.val).tests.Q →ₗ[ℂ] (Y m).tests.Q),
    NormalizedTerm U c ∧
    (∀ y, U.L.chart.j ((D.lower m).L.chart.j y) = (D.lower r.val).L.chart.j y) ∧
    let b := (D.lower m).L.chart.i (A.D.cen z)
    let v := fun i => U.L.chart.j (b * q i)
    (∀ y, y * b = b * y) ∧ (∀ i, (D.S.A (q i)).D.cen (t i) = b) ∧
    (∀ i, u z ∈ closure (pointOrbit (Y r.val) (v i))) ∧
    ∃ (N : Type) (_ : PartialOrder N) (_ : Fintype N) (G : N → SourceSpace F)
      (L : ∀ g, SourceLevi (G g) (Y r.val)) (H : PointFamily.{w} L) (P : PointMeasures H)
      (J : InvariantInputs (D.upper r.val)) (s : D.Param p → ℂ) (d : I → ℂ),
    (∃ h : (Y r.val).tests.Q, ∀ᶠ y in 𝓝 (u z),
      J.integral (P.generator y).val x = (P.generator y).val h) ∧
    (∀ᶠ a in l, D.level p ⊥ r.val x a = s a * J.integral (P.generator (u a)).val x) ∧
    (∀ i, ((D.S.B (q i)).ambient (e i r)).row
      ((D.S.B (q i)).translated (e i r) (t i)) x = d i * J.integral (P.generator (v i)).val x) ∧
    ∀ (f : SchwartzBruhat (rationalPoints (Y r.val).G)) (g : SchwartzBruhat (rationalPoints (Y m).G)),
      (∀ y, g y = U.L.chart.constant (Y r.val).D.ω f y) →
      (∀ i, d i * (P.generator (v i)).val ((Y r.val).tests.classOf f) =
        (D.S.d (q i)).val ((Y m).tests.classOf (leftTranslate b⁻¹ g))) ∧
      ∀ h : SchwartzBruhat (rationalPoints (Y ⊤).G),
        (∀ y, h y = (D.lower m).L.chart.constant (Y m).D.ω g y) →
        ∀ᶠ a in l, s a * (P.generator (u a)).val ((Y r.val).tests.classOf f) =
          ((D.G ⊥).d p).val ((Y ⊤).tests.classOf (leftTranslate (A.D.cen a)⁻¹ h))

end Langlands.Stabilization.Local.Weighted.InductionInterval
